import RCompress.Algorithms.ZstdStage

namespace RCompress.Zstd.BitPath.Stage
open LZ RCompress.Zstd.Quotient RCompress.Zstd.Seq Wire

variable {g : Graph} {bank : Ranges} {rows : Rows} {i limit p d n : Nat} {u : Pending}
  {x : Entry} {final : Bool} {ts : List Token}

def emit (g : Graph) (i : Nat) (rows : Rows) (final : Bool) : Token → List Pending
  | .lit _ => []
  | .copy d n =>
    if final then [last g i d n] else (rows (i+n)).map (previous d n)

def options (g : Graph) (bank : Ranges) (rows : Rows) (i : Nat) (final : Bool) :=
  ((spansAt bank i).flatMap Span.tokens).flatMap (emit g i rows final)

theorem member (g : Graph) (bank : Ranges) (rows : Rows) (i p : Nat) (x : Entry) :
    x ∈ copies g bank rows i p ↔
      ∃ f, ∃ y ∈ options g bank rows i f, assign f p y = x := by
  constructor
  · intro mem
    obtain ⟨t,found,take⟩ := List.mem_flatMap.mp mem
    cases t with
    | lit => contradiction
    | copy d n =>
      rcases List.mem_cons.mp take with rfl | later
      · exact ⟨true,_,List.mem_flatMap.mpr ⟨_,found,by rw [emit,ite_eq_left rfl];exact List.mem_cons_self⟩,
          assign_last ..⟩
      obtain ⟨v,h,rfl⟩ := List.mem_map.mp later
      exact ⟨false,_,List.mem_flatMap.mpr
        ⟨_,found,List.mem_map.mpr ⟨v,h,rfl⟩⟩,assign_prev ..⟩
  · rintro ⟨f,y,mem,rfl⟩
    obtain ⟨t,head,rest⟩ := List.mem_flatMap.mp mem
    refine List.mem_flatMap.mpr ⟨t,head,?_⟩
    cases t with
    | lit => contradiction
    | copy d n =>
      cases f with
      | false =>
        obtain ⟨v,h,rfl⟩ := List.mem_map.mp rest
        rw [assign_prev]
        exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨v,h,rfl⟩)
      | true =>
        have eq : y = last g i d n := List.mem_singleton.mp rest
        rw [eq,assign_last]
        exact List.mem_cons_self

theorem well (ready : Live g) (stored : Known g bank) (here : i < g.input.size)
    (hist : History g limit (i+1) rows)
    (mem : u ∈ options g bank rows i final) : Well final u := by
  have take := (member _ _ _ _ 0 (assign final 0 u)).mpr ⟨final,u,mem,rfl⟩
  have ml := (copies_sound ready stored here (Nat.zero_le _) (Nat.zero_le _) hist take).state.2
  have l : u.label.state.ml < 3 := ml
  rw [options,stored i here] at mem
  obtain ⟨t,hit,candidate⟩ := List.mem_flatMap.mp mem
  cases t with
  | lit => contradiction
  | copy d n =>
    cases final with
    | true =>
      have eq : u = last g i d n := List.mem_singleton.mp candidate
      exact ⟨⟨by rw [eq];exact Nat.zero_lt_succ _,l⟩,by rw [eq];intro;rfl⟩
    | false =>
      obtain ⟨x,valid,rfl⟩ := List.mem_map.mp candidate
      obtain ⟨z,zmem,sub⟩ := List.mem_flatMap.mp hit
      obtain ⟨rfl,small,big⟩ := Span.mem.mp sub
      have bounds := (Graph.thin_valid zmem small big).1.move
      have row := hist (i+n) (Nat.add_le_add_left bounds.1 _) bounds.2
      exact ⟨⟨(row.sound x valid).state.1,l⟩,by simp⟩

theorem same_ll (a b : Pending) (va : Well true a) (vb : Well true b) :
    a.label.le b.label ∨ b.label.le a.label := by
  simp only [Label.le,gap,FSE.penalty,va.2 rfl,vb.2 rfl,Nat.lt_irrefl,↓reduceIte]
  repeat' first | omega | split

theorem one (xs : List Pending) (ok : ∀ x ∈ xs, Well true x) :
    (Frontier.prune Pending.label xs).length ≤ 1 := by
  have good := Frontier.pruned Pending.label xs
  cases h : Frontier.prune Pending.label xs with
  | nil => simp
  | cons x ys =>
    cases ys with
    | nil => simp
    | cons y zs =>
      rw [h] at good
      have sep := (List.pairwise_cons.mp good.apart).1 y List.mem_cons_self
      have a := ok x (good.sub List.mem_cons_self)
      have b := ok y (good.sub (List.mem_cons_of_mem _ List.mem_cons_self))
      exact False.elim ((same_ll x y a b).elim sep.1 sep.2)

end RCompress.Zstd.BitPath.Stage

namespace RCompress.Zstd.BitPath.Stage
open LZ RCompress.Zstd.Quotient RCompress.Zstd.Seq Wire

structure Staged where
  ending : List Pending
  earlier : List Pending
  deriving Inhabited

def Staged.get (s : Staged) (final : Bool) := if final then s.ending else s.earlier

def stage (g : Graph) (bank : Ranges) (rows : Rows) (i : Nat) : Staged :=
  ⟨Frontier.prune Pending.label (options g bank rows i true),
    Frontier.prune Pending.label (options g bank rows i false)⟩

def Staged.release (s : Staged) (p : Nat) :=
  (s.ending.map (assign true p)) ++ (s.earlier.map (assign false p))

theorem released (s : Staged) (x : Entry) (p : Nat) :
    x ∈ s.release p ↔ ∃ f, ∃ y ∈ s.get f, assign f p y = x := by
  simp only [Staged.release,List.mem_append,List.mem_map,Bool.exists_bool,Staged.get]
  simp [or_comm]

def Serves (g : Graph) (limit i : Nat) (s : Staged) :=
  s.ending.length + s.earlier.length ≤ 4 ∧
  ∀ p, p ≤ i → p ≤ limit →
    (∀ x ∈ s.release p, Valid g limit i p x) ∧
    (∀ d n ts, Target g limit i p (.copy d n :: ts) →
      ∃ x ∈ s.release p, x.label.le (key p (.copy d n :: ts)))

variable {g : Graph} {bank : Ranges} {rows : Rows} {i limit p : Nat}

theorem serves (ready : Live g) (known : Known g bank) (here : i < g.input.size)
    (hist : History g limit (i+1) rows) : Serves g limit i (stage g bank rows i) := by
  have all (f : Bool) : Frontier.Good Pending.label ((stage g bank rows i).get f)
      (options g bank rows i f) := by
    cases f <;> exact Frontier.pruned ..
  have safe (f : Bool) := fun y h => well (final := f) (u := y) ready known here hist h
  constructor
  · exact Nat.add_le_add (one _ (safe true))
      (Frontier.bound (fun x h => (safe false x h).1))
  intro p low bounded
  constructor
  · intro x mem
    obtain ⟨f,y,hy,eq⟩ := (released _ _ _).mp mem
    have claim := (member _ _ _ _ p x).mpr ⟨f,y,(all f).sub hy,eq⟩
    exact copies_sound ready known here low bounded hist claim
  · intro d n ts path
    obtain ⟨x,hx,le⟩ := copies_cover ready known here low hist path
    obtain ⟨f,y,hy,rfl⟩ := (member _ _ _ _ p x).mp hx
    obtain ⟨z,hz,cheaper⟩ := (all f).cover y hy
    have small : p ≤ 131071 := by have := ready.size;omega
    have better := monotone (safe f z ((all f).sub hz)) (safe f y hy) small cheaper
    exact ⟨_,(released _ _ _).mpr ⟨f,z,hz,rfl⟩,better.trans le⟩

end RCompress.Zstd.BitPath.Stage
