import RCompress.Algorithms.Reservation.GrowthConstraint
import RCompress.Algorithms.Reservation.BudgetPotential

namespace RCompress.LZ.Reservation

namespace Joint

theorem square (x y : Nat) : 2*(x*y) ≤ x*x + y*y := by
  have h := productLE x y
  grind

/-- Work in scaled growth coordinates t = d*y. The integer deficit
    gives a quadratic lower bound after a linear rounding penalty. -/
theorem quadratic {r a d x t : Nat} (coefficient : 2*a ≤ r)
    (deficit : r*a+1 ≤ a*a+r*d) (bound : t ≤ a*x+3*d) :
    r*x*t + x*x ≤ t*t + r*d*x*x + 3*r*d*x := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le coefficient
  have sq := square (a*x) t
  have gap := Nat.mul_le_mul_right (x*x) deficit
  have cost := Nat.mul_le_mul_left (k*x) bound
  grind

theorem space {r d a y x : Nat} (pos : 0 < d) (lo : 4*d ≤ r)
    (cap : a ≤ 2*d) (next : y*d ≤ a*x+3*d) (large : 12*r*d ≤ x) :
    0 < x ∧ y ≤ 3*x := by
  have span : 3 ≤ 12*r*d := by
    have rpos : 1 ≤ r := by omega
    have h := Nat.mul_le_mul_right d (Nat.mul_le_mul_left 12 rpos)
    omega
  have xbig : 3 ≤ x := by omega
  refine ⟨by omega,Nat.le_of_mul_le_mul_right ?_ pos⟩
  have h := Nat.mul_le_mul_right x cap
  have n := Nat.mul_le_mul_right d xbig
  grind

end Joint

end RCompress.LZ.Reservation
