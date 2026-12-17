import RCompress.Algorithms.Reservation.InversePayment
import RCompress.Algorithms.Reservation.InverseDepth
import RCompress.Algorithms.Reservation.LeastGrowth
import RCompress.Algorithms.Reservation.UniformFrontier

namespace RCompress.LZ.Reservation

namespace Inverse

def Safe (h p r d : Nat) :=
  let a := factor h p d
  d < a ∧ a*a ≤ r*(a-d)

instance (h p r d : Nat) : Decidable (Safe h p r d) := by
  unfold Safe
  infer_instance

variable {h p d r : Nat}

theorem always (pos : 0 < d) (safe : Safe h p r d) (v : Nat) :
    Valid (ratio h p r d pos) v (path h p d v) := by
  induction v using Nat.strongRecOn with
  | ind v ih =>
    rcases Nat.eq_zero_or_pos v with z|live
    · subst v;exact start _
    have room := Nat.le_of_lt safe.1
    rw [splitPath pos room live]
    exact more (ih _ (contract pos room live).2) (safeEdge pos safe.1 safe.2 live)

theorem exact (pos : 0 < d) (safe : Safe h p r d) (v : Nat) :
    oracle (ratio h p r d pos) v = some (path h p d v) ∧
      (path h p d v).length ≤ min v (Joint.depth (factor h p d) d v) ∧
      ∀ xs, Valid (ratio h p r d pos) v xs →
        (path h p d v).sum ≤ xs.sum ∧ (path h p d v).length ≤ xs.length := by
  have ok := always pos safe v
  have room := Nat.le_of_lt safe.1
  exact ⟨correct.mpr (optimal pos room ok),logarithmic pos safe.1 v,jointMinimum pos room ok⟩

theorem throughTwo (pos : 0 < d) (cap : factor h p d ≤ 2*d) :
    Safe h p r d ↔ Joint.Uniform h p r d pos := by
  have eq : Joint.speed h p d = factor h p d := Nat.min_eq_right cap
  rw [Joint.frontier,Joint.Feasible,eq]
  rfl

end Inverse

end RCompress.LZ.Reservation
