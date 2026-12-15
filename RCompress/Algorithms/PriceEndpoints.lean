import RCompress.Cost.CurveBounds

namespace RCompress.Deflate.Describe.Number.Cache
open Joint

structure Pair where
  n : Nat
  cold : Option Nat
  peak : Option Nat
  deriving BEq, Repr

def record (r s d n : Nat) : Pair :=
  ⟨n,ask r s d n 0,if n < 11 then none else ask r s d n 7⟩

def Pair.read (u : Pair) (l : Nat) : Option Nat :=
  if l = 0 ∨ u.n < 11 then u.cold
  else u.peak.map fun y => min (y-u.n/138*(7-l)) (height u.n*(l+7))

variable {r s d n l k x : Nat} {c : Counts}

theorem none_used (ok : permits r s d n l c) (small : n < 11 ∨ l = 0) :
    c.t = 0 := by
  rcases small with size|miss
  · have bound := ok.1
    unfold Counts.least at bound;omega
  · have use : c.t = 0 ∨ 0 < l := ok.2.2.2.2.2.2.2
    omega

theorem no_long (h : c.t = 0) : billAt r s d l c = billAt r s d k c := by
  simp [billAt,bill,Joint.repeated,h]

theorem direct (size : n < 11) (ok : Least r s d n l x) : Least r s d n k x := by
  obtain ⟨⟨c,valid,price⟩,best⟩ := ok
  have cold := none_used valid (Or.inl size)
  refine ⟨⟨_,change valid (Or.inr cold),(no_long cold).trans price⟩,?_⟩
  intro v ready
  have unused := none_used ready (Or.inl size)
  exact Nat.le_trans (best _ (change ready (Or.inr unused))) (Nat.le_of_eq (no_long unused))

theorem constant (size : n < 11) (low : k ≤ 7) (high : l ≤ 7) :
    ask r s d n k = ask r s d n l := by
  apply Option.ext
  intro v
  rw [specification _ _ _ _ low,specification _ _ _ _ high]
  exact ⟨direct size,direct size⟩

theorem replay (r s d n : Nat) (limit : l ≤ 7) :
    (record r s d n).read l = ask r s d n l := by
  unfold record Pair.read
  dsimp only
  by_cases stop : l = 0 ∨ n < 11
  · rw [ite_eq_left stop]
    rcases stop with rfl|small
    · rfl
    · exact constant small (by decide) limit
  · rw [ite_eq_right stop]
    have hi : 11 ≤ n := by omega
    obtain ⟨y,top⟩ := available r s d hi (by decide : 0 < 7) (by decide)
    obtain ⟨x,hit⟩ := available r s d hi (by omega : 0 < l) limit
    rw [ite_eq_right (by omega : ¬n < 11),top,hit,Option.map_some]
    exact congrArg some (equality hi (by omega) limit ((specification _ _ _ _ limit).mp hit)
      ((specification _ _ _ _ (by decide)).mp top)).symm

end RCompress.Deflate.Describe.Number.Cache
