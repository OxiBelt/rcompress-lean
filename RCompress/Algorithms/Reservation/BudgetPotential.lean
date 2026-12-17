import RCompress.Algorithms.Reservation.Reservation

namespace RCompress.LZ.Reservation

theorem productLE (x y : Nat) : 4*(x*y) ≤ (x+y)*(x+y) := by
  rcases Nat.le_total x y with le|le
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
    have eq : (x+(x+d))*(x+(x+d)) = 4*(x*(x+d)) + d*d := by grind
    rw [eq];omega
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
    have eq : (y+d+y)*(y+d+y) = 4*((y+d)*y) + d*d := by grind
    rw [eq];omega

variable {d r x y s : Nat}

theorem slack (strict : r < 4*d) (paid : (s+y)*d ≤ r*(x+1)) (large : 8*d ≤ x) :
    2*d*(s+y) + x ≤ 8*d*x := by
  have below := Nat.mul_le_mul_right (x+1) (show r+1 ≤ 4*d from strict)
  grind

/-- Above the small initial region, the ratio of cumulative work to
    current capacity must increase by at least 1/(8d) per event. -/
theorem slope (strict : r < 4*d) (paid : (s+y)*d ≤ r*(x+1)) (large : 8*d ≤ x) :
    8*d*s*y + x*y ≤ 8*d*(s+y)*x := by
  have a := Nat.mul_le_mul_right (s+y) (slack strict paid large)
  have b := Nat.mul_le_mul_left (2*d) (productLE s y)
  grind

theorem stepIndex {i : Nat}
    (strict : r < 4*d) (paid : (s+y)*d ≤ r*(x+1)) (large : 8*d ≤ x)
    (old : i*x ≤ 8*d*s) :
    (i+1)*y ≤ 8*d*(s+y) := by
  have a := Nat.mul_le_mul_right y old
  have b := slope strict paid large
  apply Nat.le_of_mul_le_mul_right _ (show 0 < x by omega)
  grind

end RCompress.LZ.Reservation
