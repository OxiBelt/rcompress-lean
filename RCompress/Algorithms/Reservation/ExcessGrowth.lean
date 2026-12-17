import RCompress.Algorithms.Reservation.UniversalInversion
import RCompress.Algorithms.Reservation.PlannerCosts

namespace RCompress.LZ.Reservation

namespace Inverse

variable {h p r d v : Nat}

theorem small (pos : 0 < d) (room : d ≤ factor h p d) (cap : v*d ≤ r) :
    Valid (ratio h p r d pos) v (path h p d v) := by
  induction v using Nat.strongRecOn with
  | ind v ih =>
    rcases Nat.eq_zero_or_pos v with z|live
    · subst v;exact start _
    let j := parent h p d v
    have lt : j < v := (contract pos room live).2
    have low := Nat.le_trans (Nat.mul_le_mul_right d (Nat.le_of_lt lt)) cap
    rw [splitPath pos room live]
    apply more (ih j lt low)
    rw [charges]
    refine ⟨lt,fits (Nat.lt_of_lt_of_le pos room),?_⟩
    have bound := Nat.le_trans (Plan.triangle (order pos room j))
      (Nat.mul_le_mul_left j (show j+1 ≤ v from lt))
    have prior : (path h p d j).sum ≤ j*v := by omega
    have sum : (path h p d j).sum+v ≤ (j+1)*v := by rw [Nat.succ_mul];omega
    have exactStep := Nat.mul_le_mul_right d sum
    rw [Nat.mul_assoc (j+1)] at exactStep
    rw [Nat.mul_comm r]
    exact Nat.le_trans exactStep (Nat.mul_le_mul_left _ cap)

theorem throughFour (pos : 0 < d) (all : Joint.Uniform h p r d pos) (tiny : v ≤ 4) :
    Valid (ratio h p r d pos) v (path h p d v) := by
  have ⟨one,two,rate⟩ := Joint.strictMemory all
  exact small pos (by unfold factor;omega) (Nat.le_trans (Nat.mul_le_mul_right d tiny) rate)

theorem minimalFailure :
    Joint.Uniform 5 6 4 1 (by decide) ∧
    ¬ Valid (fixed 5 6 4) 5 (path 5 6 1 5) ∧
    oracle (fixed 5 6 4) 5 = some [5,1] ∧
    oracle (fixed 5 6 4) 6 = some (path 5 6 1 6) := by
  refine ⟨(Joint.frontier ..).mpr (by decide),?_,by decide,by decide⟩
  intro ok
  have bad : accepts (fixed 5 6 4) (path 5 6 1 5) = false := by decide
  have yes := (acceptsIff (fixed 5 6 4) (path 5 6 1 5)).mpr ok
  contradiction

end Inverse

end RCompress.LZ.Reservation
