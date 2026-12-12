import RCompress.Algorithms.HashIndex

namespace RCompress.LZ
open HashIndex

/-- A length interval at a fixed distance. -/
structure Span where
  distance : Nat
  lo : Nat
  hi : Nat
  deriving Repr, BEq, DecidableEq, Inhabited

def Span.contains (s : Span) (d n : Nat) :=
  s.distance = d ∧ s.lo ≤ n ∧ n ≤ s.hi

def Span.tokens (s : Span) :=
  (List.range' s.lo (s.hi+1-s.lo)).map (Token.copy s.distance)

theorem Span.mem {s : Span} {d n : Nat} : .copy d n ∈ s.tokens ↔ s.contains d n := by
  simp [tokens,contains,List.mem_range']
  constructor
  · rintro ⟨⟨i,lt,rfl⟩,eq⟩
    exact ⟨eq,by omega,by omega⟩
  · rintro ⟨eq,lo,hi⟩
    exact ⟨⟨n-s.lo,by omega,by omega⟩,eq⟩

theorem Span.no_literal {s : Span} {b : UInt8} : .lit b ∉ s.tokens := by simp [tokens]

/-- Explicit budget per position. Zero means literals only. -/
structure Graph where
  limits : Limits
  input : Buffer
  index : Index
  depth : Nat

namespace Graph

def indexed (p : Limits) (a : Buffer) (slots depth : Nat) : Graph :=
  ⟨p,a,build slots a,depth⟩

def visits (g : Graph) (i : Nat) := (row g.index i).take g.depth

def Allowed (g : Graph) (i : Nat) (t : Token) :=
  Edge g.limits g.input i t ∧
    match t with
    | .lit _ => True
    | .copy d _ => i-d ∈ g.visits i

def Route (g : Graph) : Nat → List Token → Prop
  | i,[] => g.input.size ≤ i
  | i,t::ts => g.Allowed i t ∧ g.Route (i+t.size) ts

def test (g : Graph) (i j : Nat) : Option Span :=
  if j < i ∧ i-j ≤ g.limits.window then
    let n := matchLength g.limits g.input i (i-j)
    if minimum g.limits ≤ n then some ⟨i-j,minimum g.limits,n⟩ else none
  else none

def candidates (g : Graph) (i : Nat) :=
  (g.visits i).filterMap (g.test i)

def edges (g : Graph) (i : Nat) :=
  (g.input[i]?).toList.map Token.lit ++ (g.candidates i).flatMap Span.tokens

variable {p : Limits} {a : Buffer} {i j d n depth slots : Nat} {g : Graph} {s : Span} {ts : List Token}

theorem visit_limit (g : Graph) (i : Nat) : (g.visits i).length ≤ g.depth := by
  rw [visits,List.length_take];exact Nat.min_le_left ..

theorem count_limit (g : Graph) (i : Nat) : (g.candidates i).length ≤ g.depth :=
  Nat.le_trans (List.length_filterMap_le _ _) (g.visit_limit i)

theorem span_iff :
    (∃ s ∈ g.candidates i, s.contains d n) ↔ g.Allowed i (.copy d n) := by
  simp only [candidates,List.mem_filterMap,Allowed,edge_interval]
  constructor
  · rintro ⟨s,⟨j,mem,hit⟩,same,lo,hi⟩
    simp only [test] at hit
    split at hit
    next ok =>
      split at hit
      next =>
        cases hit
        simp only at same lo hi
        subst d
        exact ⟨⟨by omega,by omega,ok.2,lo,hi⟩,by rwa [Nat.sub_sub_self (Nat.le_of_lt ok.1)]⟩
      next => contradiction
    next => contradiction
  · rintro ⟨⟨pos,le,win,low,high⟩,h⟩
    have lt : i-d < i := by omega
    refine ⟨⟨d,minimum g.limits,matchLength g.limits g.input i d⟩,
      ⟨i-d,h,?_⟩,rfl,low,high⟩
    simp [test,lt,Nat.sub_sub_self le,win,Nat.le_trans low high]

theorem edges_iff {t : Token} : t ∈ g.edges i ↔ g.Allowed i t := by
  cases t with
  | lit b =>
    simp only [edges,List.mem_append,List.mem_flatMap,Span.no_literal,and_false,
      exists_false,or_false,Allowed,literal,and_true]
    cases g.input[i]? <;> simp [eq_comm]
  | copy d n =>
    rw [← span_iff]
    simp [edges,List.mem_flatMap,Span.mem]

theorem legal_route (ok : g.Route i ts) : Parse g.limits g.input i ts := by
  induction ts generalizing i with
  | nil => exact parse_nil.mpr ok
  | cons t ts ih =>
    rw [Route] at ok
    exact parse_cons.mpr ⟨ok.1.1,ih ok.2⟩

/-- A strictly decreasing row below i can put at most i-j-1
    other positions ahead of j, regardless of hash collisions. -/
theorem near {row : List Nat} (desc : row.Pairwise (· > ·)) (small : ∀ x ∈ row, x < i)
    (mem : j ∈ row) (le : i-j ≤ depth) : j ∈ row.take depth := by
  induction row generalizing i depth with
  | nil => contradiction
  | cons x xs ih =>
    have first := small _ List.mem_cons_self
    obtain ⟨less,sorted⟩ := List.pairwise_cons.mp desc
    have := small j mem
    obtain _|depth := depth
    · omega
    rw [List.take_succ_cons]
    rcases List.mem_cons.mp mem with eq | rest
    · exact List.mem_cons.mpr (.inl eq)
    · exact List.mem_cons_of_mem _ (ih (i := x) sorted less rest (by omega))

theorem full_iff {t : Token} (length : 3 ≤ p.minLength) (budget : p.window ≤ depth) :
    (indexed p a slots depth).Allowed i t ↔ Edge p a i t := by
  refine ⟨And.left,fun valid => ⟨valid,?_⟩⟩
  cases t with
  | lit => trivial
  | copy d n =>
    obtain ⟨range,pos,avail,size,_⟩ := edge_copy.mp valid
    have := range.2.1
    have window := range.1
    have here : i < a.size := by omega
    exact near (row_order _ a i) (fun _ inside => (row_iff here).mp inside |>.1)
      (present length valid slots) (by change i-(i-d) ≤ depth;omega)

theorem complete_iff (length : 3 ≤ p.minLength) (budget : p.window ≤ depth) :
    (indexed p a slots depth).Route i ts ↔ Parse p a i ts := by
  induction ts generalizing i with
  | nil => exact parse_nil.symm
  | cons t ts ih =>
    rw [Route,parse_cons,full_iff length budget]
    exact and_congr Iff.rfl (ih (i := i+t.size))

end Graph
end RCompress.LZ
