import RCompress.Algorithms.Reservation.OnlineLimits

namespace RCompress.LZ.Reservation

/-- All three rational caps use a shared positive denominator. -/
def ratio (held peak writes unit : Nat) (_positive : 0 < unit) : Budget where
  cap n := ⟨held*n/unit,peak*n/unit,writes*n/unit⟩
  monotone := by
    intro i j le
    exact ⟨Nat.div_le_div_right (Nat.mul_le_mul_left held le),
      Nat.div_le_div_right (Nat.mul_le_mul_left peak le),
      Nat.div_le_div_right (Nat.mul_le_mul_left writes le)⟩

theorem meets (b : Bill) (h p r d n : Nat) (pos : 0 < d) :
    b.within ((ratio h p r d pos).cap n) ↔
      b.held*d ≤ h*n ∧ b.peak*d ≤ p*n ∧ b.writes*d ≤ r*n := by
  simp only [Bill.within,ratio,Nat.le_div_iff_mul_le pos]

def fixed (h p r : Nat) := ratio h p r 1 (by decide)

theorem fixedCap (h p r n : Nat) :
    (fixed h p r).cap n = ⟨h*n,p*n,r*n⟩ := by simp [fixed,ratio]

def Below (p q : Budget) := ∀ n, (p.cap n).within (q.cap n)

theorem change {p q : Budget} {v : Nat} {xs : List Nat} (ok : Valid p v xs) (le : Below p q) :
    Valid q v xs := by
  refine ⟨ok.1,?_⟩
  intro n positive room
  have before := ok.2 n positive room
  have bigger := le n
  unfold Bill.within at *
  omega

theorem larger {a b c x y z : Nat} (h : a ≤ x) (p : b ≤ y) (r : c ≤ z)
    (d : Nat) (pos : 0 < d) : Below (ratio a b c d pos) (ratio x y z d pos) := by
  intro n
  exact ⟨Nat.div_le_div_right (Nat.mul_le_mul_right n h),
    Nat.div_le_div_right (Nat.mul_le_mul_right n p),
    Nat.div_le_div_right (Nat.mul_le_mul_right n r)⟩

end RCompress.LZ.Reservation
