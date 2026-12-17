import RCompress.Algorithms.Reservation.FiniteObstruction
import RCompress.Algorithms.Reservation.Twice

namespace RCompress.LZ.Reservation

theorem charged (h p r d : Nat) (pos : 0 < d) :
    Traffic (ratio h p r d pos) r d := by
  intro n _
  exact Nat.div_mul_le_self _ _

theorem exactFactor {h p r d : Nat} (pos : 0 < d) (held : 2*d ≤ h) (peak : 3*d ≤ p) :
    (∀ n, ∃ plan, Valid (ratio h p r d pos) n plan) ↔ 4*d ≤ r := by
  constructor
  · intro all
    apply Nat.le_of_not_gt
    intro strict
    exact noUniform strict (fun v => ⟨_,charged h p r d pos,all v⟩)
  · intro writes n
    refine ⟨doubling n,change (twiceHeld n) ?_⟩
    intro i
    rw [fixedCap,meets]
    dsimp only
    have a := Nat.mul_le_mul_right i held
    have b := Nat.mul_le_mul_right i peak
    have c := Nat.mul_le_mul_right i writes
    grind

theorem certificate (r d : Nat) (pos : 0 < d) :
    (∀ v, ∃ p : Budget, Traffic p r d ∧ ∃ plan, Valid p v plan) ↔ 4*d ≤ r := by
  refine ⟨fun all => Nat.le_of_not_gt (fun less => noUniform less all),?_⟩
  intro high v
  exact ⟨_,charged (2*d) (3*d) r d pos,
    (exactFactor pos (Nat.le_refl _) (Nat.le_refl _)).mpr high v⟩

end RCompress.LZ.Reservation
