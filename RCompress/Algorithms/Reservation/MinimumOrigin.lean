import RCompress.Algorithms.Reservation.PriceConstraints

namespace RCompress.LZ.Reservation

namespace Inverse

/-- Memory alone permits a step from x to y when both inequalities
    hold. Strict growth and the cumulative write bill are separate. -/
def Fits (h p d x y : Nat) := y*d ≤ h*(x+1) ∧ (x+y)*d ≤ p*(x+1)

instance (h p d x y : Nat) : Decidable (Fits h p d x y) := by
  unfold Fits
  infer_instance

def factor (h p d : Nat) := min h (p-d)

def parent (h p d y : Nat) :=
  max ((y*d-1)/h) ((y*d-d-1)/(p-d))

variable {h p d x y r s : Nat}

theorem division {a b : Nat} (pos : 0 < a) (x : Nat) :
    (b-1)/a ≤ x ↔ b ≤ a*(x+1) := by
  rw [Nat.div_le_iff_le_mul pos,Nat.mul_comm a,Nat.add_mul,Nat.one_mul]
  omega

theorem inverse (room : 0 < factor h p d) :
    parent h p d y ≤ x ↔ Fits h p d x y := by
  unfold factor at room
  have pos : d < p := by omega
  rw [parent,Nat.max_le,division (by omega),division (by omega),Fits]
  have le := Nat.mul_le_mul_right (x+1) (Nat.le_of_lt pos)
  rw [Nat.sub_mul,Nat.add_mul,Nat.mul_add d,Nat.mul_one,Nat.mul_comm d]
  rw [Nat.mul_add d,Nat.mul_one,Nat.mul_comm d] at le
  omega

theorem fits (room : 0 < factor h p d) :
    Fits h p d (parent h p d y) y :=
  (inverse room).mp (Nat.le_refl _)

theorem charges (pos : 0 < d) :
    Can (ratio h p r d pos) x s y ↔ x < y ∧ Fits h p d x y ∧
      (s+y)*d ≤ r*(x+1) := by
  rw [Can,meets,Fits]
  simp only [and_assoc]

end Inverse

end RCompress.LZ.Reservation
