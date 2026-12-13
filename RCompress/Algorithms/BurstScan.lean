import RCompress.Algorithms.BurstOptimal

namespace RCompress.Brotli.Encode.Optimal.Burst
open Cache

def plateau (s : Shape) (xs : List Item) :=
  match xs with
  | [] => s
  | [_] => s.tick true
  | [_,_] => (s.tick true).tick true
  | _ => ((s.tick true).tick true).tick true

def after (v : Live) (rev : List Item) : Live := ⟨v.base,plateau v.allowed rev⟩

def original (v : Live) (rev : List Item) := segment v.base.last rev.reverse

def repeated (d : Nat) : Phrase → Option Item
  | .back xs e n => if e = d then some ⟨xs,n⟩ else none
  | .tail _ => none

theorem full (s : Shape) :
    (((s.tick true).tick true).tick true).tick true = ((s.tick true).tick true).tick true := by
  have yes : ∀ i : Fin 24, let s := shape i
    (((s.tick true).tick true).tick true).tick true = ((s.tick true).tick true).tick true := by
    decide +kernel
  simpa only [shape_rank] using yes s.rank

theorem front (s : Shape) (xs : List Item) : plateau s xs = landing s xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rw [landing,← ih]
    match xs with
    | [] | [_] | [_,_] => rfl
    | _::_::_::_ => exact (full s).symm

theorem sameLength (s : Shape) (a b : List Item) (eq : a.length = b.length) :
    landing s a = landing s b := by
  induction a generalizing b s with
  | nil => cases b <;> first | rfl | contradiction
  | cons _ a ih =>
    cases b with
    | nil => contradiction
    | cons _ b => exact ih _ _ (Nat.succ.inj eq)

theorem endState (v : Live) (rev : List Item) : after v rev = endpoint v rev.reverse := by
  rw [after,endpoint,front,sameLength v.allowed rev rev.reverse (List.length_reverse ..).symm]

theorem absorbedItem {v : Live} (rev : List Item) {q : Phrase} {a : Item}
    (hit : repeated v.base.last q = some a) : original v (a::rev) = original v rev ++ [q] := by
  have eq : q = a.part v.base.last := by
    cases q with
    | tail => contradiction
    | back xs d n =>
      by_cases e : d = v.base.last
      · subst d;simp [repeated] at hit;subst a;rfl
      · simp [repeated,e] at hit
  rw [original,List.reverse_cons,segment,List.map_append,List.map_singleton,eq]
  rfl

def regular (m : Config) (p : Rates) (v : Live) (ps : List Phrase) (later : Row) :=
  (prepare v [] ps).foldl (finish m p) later

theorem regular_ok {w : Nat} {ps qs : List Phrase} {m : Config} {p : Rates} {v : Live} {later : Row}
    (width : legal w) (fits : ∀ q ∈ ps, Feasible w q)
    (rest : Correct m p (v.scan ps) qs later) :
    Correct m p v (ps++qs) (regular m p v ps later) := by
  have go (v : Live) (ps : List Phrase) (fits : ∀ q ∈ ps, Feasible w q)
      (rest : Correct m p (v.scan ps) qs later) (acc : List Frame) :
      ∃ row, (prepare v acc ps).foldl (finish m p) later = acc.foldl (finish m p) row ∧
        Correct m p v (ps++qs) row := by
    induction ps generalizing v acc with
    | nil => exact ⟨later,rfl,rest⟩
    | cons q ps ih =>
      obtain ⟨ok,next⟩ := List.forall_mem_cons.mp fits
      obtain ⟨row,hit,valid⟩ := ih (fast v q) next (by rw [fast_eq];exact rest) ((v,q)::acc)
      refine ⟨fill m p v q row,hit,?_⟩
      intro i live
      simp [get,fill,i.isLt,live]
      exact step_ok width ok live valid
  obtain ⟨row,hit,ok⟩ := go v ps fits rest []
  rw [regular,hit];exact ok

end RCompress.Brotli.Encode.Optimal.Burst
