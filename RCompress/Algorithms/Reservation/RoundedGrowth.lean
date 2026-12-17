import RCompress.Algorithms.Reservation.JointRatios

namespace RCompress.LZ.Reservation

namespace Joint

/-- Demand just exceeded x. Round the allowed destination down. -/
def target (a d x : Nat) := a*(x+1)/d

variable {a d : Nat}

theorem rounded (pos : 0 < d) (x : Nat) :
    target a d x*d ≤ a*(x+1) ∧ a*(x+1) < (target a d x+1)*d :=
  ⟨Nat.div_mul_le_self _ _,(Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self _)⟩

theorem lower (pos : 0 < d) (above : d < a) (x : Nat) :
    x < target a d x ∧ a*x ≤ target a d x*d := by
  have high := (rounded (a := a) pos x).2
  have up := Nat.mul_le_mul_right (x+1) (Nat.le_of_lt above)
  rw [Nat.mul_add,Nat.mul_one,Nat.add_mul,Nat.one_mul] at high
  rw [Nat.mul_add,Nat.mul_one] at up
  have le : x*d < target a d x*d := by grind
  exact ⟨Nat.lt_of_mul_lt_mul_right le,by omega⟩

theorem memory {h p : Nat} (pos : 0 < d) (held : a ≤ h) (peak : d+a ≤ p) (x : Nat) :
    target a d x*d ≤ h*(x+1) ∧ (x+target a d x)*d ≤ p*(x+1) := by
  have each := (rounded (a := a) pos x).1
  have old := Nat.mul_le_mul_right (x+1) peak
  exact ⟨Nat.le_trans each (Nat.mul_le_mul_right _ held),by grind⟩

end Joint

end RCompress.LZ.Reservation
