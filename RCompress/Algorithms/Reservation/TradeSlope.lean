import RCompress.Algorithms.Reservation.JointRatios

namespace RCompress.LZ.Reservation

namespace Joint

/-- On the interval (1,2] the uniform traffic curve is strictly decreasing.
    No division or rounding is involved in the comparison. -/
theorem strictDecrease {a b d : Nat} (lo : d < b) (lt : b < a) (hi : a ≤ 2*d) :
    a*a*(b-d) < b*b*(a-d) := by
  let u := a-d
  let v := b-d
  have ea : a = d+u := by unfold u;omega
  have eb : b = d+v := by unfold v;omega
  have above : 0 < d := by omega
  have up : u ≤ d := by omega
  have low : v < d := by omega
  have order : v < u := by omega
  have prod : u*v < d*d :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right v up) (Nat.mul_lt_mul_of_pos_left low above)
  obtain ⟨w,ew⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt order)
  obtain ⟨z,ez⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt prod)
  have eq : b*b*u = a*a*v + w*z := by grind
  have gap := Nat.mul_pos (show 0 < w by omega) (show 0 < z by omega)
  change a*a*v < b*b*u
  omega

theorem smallerImpossible {a b d r : Nat} (lo : d < b) (lt : b < a) (hi : a ≤ 2*d)
    (exactPrice : a*a = r*(a-d)) :
    r*(b-d) < b*b := by
  have less := strictDecrease lo lt hi
  rw [exactPrice, Nat.mul_assoc,Nat.mul_comm (a-d),← Nat.mul_assoc] at less
  exact Nat.lt_of_mul_lt_mul_right less

end Joint

end RCompress.LZ.Reservation
