import RCompress.Algorithms.Reservation.ClosedMinimax
import RCompress.Algorithms.Reservation.UniformSchedule

namespace RCompress.LZ.Reservation

namespace Regret

namespace Levels

theorem prefixPrice (k : Nat) :
    (chain twice (edge twice k)).sum + (4+2*k) = 2^(k+2) := by
  induction k with
  | zero => rw [edge,chainZero];rfl
  | succ k ih =>
    rw [edgeStep,List.sum_cons,Nat.pow_succ 2 (k+2)]
    have eq := boundary (k+1)
    rw [show k+1+1 = k+2 by omega] at eq
    omega

theorem price (v : Nat) :
    let k := (v+1).log2
    (emit twice v).sum + 2*(k+1) = v + 2^(k+1) := by
  intro k
  rw [emits,policy]
  split
  next z =>
    subst v
    rfl
  next nz =>
    have pos := positiveDepth twice (by omega : 0 < v)
    obtain ⟨n,eq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
    have kEq : k = n+1 := (count v).symm.trans eq
    rw [kEq,eq,Nat.succ_eq_add_one,Nat.add_sub_cancel,List.sum_cons]
    have earlier := prefixPrice n
    rw [show n+1+1 = n+2 by omega]
    omega

theorem sameRule (v x fuel : Nat) (xs : List Nat) :
    grow twice v x xs fuel = Joint.grow 2 1 v fuel x xs := by
  induction fuel generalizing x xs with
  | zero => rfl
  | succ n ih =>
    rw [grow,Joint.grow]
    have cost : Joint.target 2 1 x = twice.high x := by simp [Joint.target,twice]
    simp only [cost,ih]

theorem certifiedRounded (v : Nat) :
    Robust (fixed 2 3 4) v (Joint.schedule 2 3 1 v) (v-(v+1).log2) := by
  have h := (minimax v).1
  rw [emit,sameRule] at h
  exact h

end Levels

end Regret

end RCompress.LZ.Reservation
