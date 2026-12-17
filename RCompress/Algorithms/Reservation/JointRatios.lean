import RCompress.Algorithms.Reservation.PriceConstraints

namespace RCompress.LZ.Reservation

namespace Joint

/-- A held multiplier h/d and a transient multiplier p/d permit
    an asymptotic growth factor of at most min(h,p-d)/d. Cap the
    proposed factor at two for the unconstrained optimum. -/
def speed (h p d : Nat) := min (2*d) (min h (p-d))

def Feasible (h p r d : Nat) :=
  let a := speed h p d
  d < a ∧ a*a ≤ r*(a-d)

instance (h p r d : Nat) : Decidable (Feasible h p r d) := by
  unfold Feasible
  infer_instance

def Uniform (h p r d : Nat) (pos : 0 < d) :=
  ∀ v, ∃ xs, Valid (ratio h p r d pos) v xs

variable {h p r d a : Nat}

theorem rates (valid : Feasible h p r d) :
    let f := speed h p d
    d < f ∧ f ≤ 2*d ∧ f ≤ h ∧ d+f ≤ p ∧ f*f ≤ r*(f-d) := by
  unfold Feasible speed at *
  dsimp only at *
  exact ⟨valid.1,by omega,by omega,by omega,valid.2⟩

theorem room (held : 2*d ≤ h) (peak : 3*d ≤ p) : speed h p d = 2*d := by
  unfold speed
  omega

theorem narrow (low : h ≤ d ∨ p ≤ 2*d) : ¬Feasible h p r d := by
  intro hit
  have data := rates hit
  omega

theorem doubling (pos : 0 < d) (held : 2*d ≤ h) (peak : 3*d ≤ p) :
    Feasible h p r d ↔ 4*d ≤ r := by
  rw [Feasible,room held peak]
  simp only [show 2*d-d = d by omega,and_iff_right (show d < 2*d by omega)]
  rw [show 2*d*(2*d) = (4*d)*d by grind]
  exact Nat.mul_le_mul_right_iff pos

end Joint

end RCompress.LZ.Reservation
