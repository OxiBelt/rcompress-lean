import RCompress.Spec.ZstdBits

namespace RCompress.Zstd.BitPath
open LZ RCompress.Zstd.Quotient RCompress.Zstd.Seq

structure Entry where
  label : Label
  head : List Token
  stop : Nat
  deriving Repr, Inhabited

def ending (g : Graph) (i : Nat) := (remaining g.input i).map Token.lit

def Entry.tokens (g : Graph) (x : Entry) := x.head ++ ending g x.stop

structure Live (g : Graph) : Prop where
  size : g.input.size ≤ 131072
  long : 3 ≤ g.limits.minLength
  order : g.Ordered

def Target (g : Graph) (cap i p : Nat) (ts : List Token) :=
  g.Route i ts ∧ Admits cap p ts ∧ Used p ts

structure Valid (g : Graph) (cap i p : Nat) (x : Entry) : Prop where
  path : Target g cap i p (x.tokens g)
  exact : x.label = key p (x.tokens g)
  state : x.label.state.Valid

structure Row (g : Graph) (cap i p : Nat) (xs : List Entry) : Prop where
  sound : ∀ x ∈ xs, Valid g cap i p x
  covers : ∀ ts, Target g cap i p ts → ∃ x ∈ xs, x.label.le (key p ts)

def History (g : Graph) (cap i : Nat) (rows : Nat → List Entry) :=
  ∀ j, i ≤ j → j ≤ g.input.size → Row g cap j 0 (rows j)

variable {g : Graph} {cap i p d n : Nat} {ts : List Token} {xs : List Entry}

theorem ending_cons (g : Graph) (live : i < g.input.size) :
    ending g i = g.seed i :: ending g (i+1) := by
  have lt : i < g.input.toList.length := by simpa
  simp only [ending,remaining,Graph.seed,List.drop_eq_getElem_cons lt,List.map_cons,
    Array.getElem_toList,Array.getElem?_eq_getElem live,Option.getD_some]

theorem ending_nil (g : Graph) (done : g.input.size ≤ i) : ending g i = [] := by
  simp [ending,remaining,List.drop_eq_nil_of_le (show g.input.toList.length ≤ i by simpa)]

theorem ending_ok (g : Graph) (i : Nat) : g.Route i (ending g i) := by
  by_cases live : i < g.input.size
  · rw [ending_cons g live,Graph.Route]
    exact ⟨Graph.seed_ok live,ending_ok g (i+1)⟩
  · have done := Nat.le_of_not_gt live
    rw [ending_nil g done,Graph.Route];exact done
termination_by g.input.size-i
decreasing_by omega

theorem no_copy (path : g.Route i ts) (none : ¬ Used p ts) : ts = ending g i := by
  induction ts generalizing i p with
  | nil => exact (ending_nil g path).symm
  | cons t ts ih =>
    rw [Graph.Route] at path
    have live := path.1.1.move
    cases t with
    | copy => simp [Used,Group.groups] at none
    | lit b =>
      have e := literal.mp path.1.1
      rw [ending_cons g (by omega),Graph.seed,e]
      exact congrArg (Token.lit b :: ·) (ih (p := p+1) path.2 none)

theorem active (h : Live g) (low : p ≤ i) (ok : g.Allowed i (.copy d n)) :
    Defaultable ⟨p,d+3,n⟩ := by
  obtain ⟨range,pos,back,fit,_⟩ := edge_copy.mp ok.1
  have := h.long
  have := h.size
  have := range.2.2.1
  simp only [Defaultable,sized]
  omega

theorem commands (h : Live g) (low : p ≤ i) (path : g.Route i ts) :
    ∀ q ∈ Group.groups p ts, Defaultable q := by
  induction ts generalizing i p with
  | nil => simp [Group.groups]
  | cons t ts ih =>
    rw [Graph.Route] at path
    cases t with
    | lit => exact ih (Nat.succ_le_succ low) path.2
    | copy d n =>
      rw [Group.groups,List.forall_mem_cons]
      exact ⟨active h low path.1,ih (Nat.zero_le _) path.2⟩

theorem state (h : Live g) (low : p ≤ i) (path : g.Route i ts) :
    (key p ts).state.Valid := by
  obtain ⟨y,fit,eq⟩ := state_of (commands h low path)
  rw [key];simp only [eq];exact class_valid fit

theorem Row.prune (row : Row g cap i p xs) :
    Row g cap i p (Frontier.prune Entry.label xs) := by
  have ok := Frontier.pruned Entry.label xs
  refine ⟨fun x mem => row.sound _ (ok.sub mem),?_⟩
  intro ts h
  obtain ⟨v,mem,le⟩ := row.covers ts h
  obtain ⟨x,valid,less⟩ := ok.cover _ mem
  exact ⟨x,valid,less.trans le⟩

theorem Row.short (row : Row g cap i p xs) :
    (Frontier.prune Entry.label xs).length ≤ 3 :=
  Frontier.bound (fun x mem => (row.sound x mem).state)

end RCompress.Zstd.BitPath
