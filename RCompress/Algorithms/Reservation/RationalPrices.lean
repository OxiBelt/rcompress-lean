import RCompress.Algorithms.Reservation.UniformFrontier

namespace RCompress.LZ.Reservation

namespace Joint

theorem minMul (a b m : Nat) : min (a*m) (b*m) = min a b*m := by
  rcases Nat.le_total a b with lo|lo
  · rw [Nat.min_eq_left lo,Nat.min_eq_left (Nat.mul_le_mul_right m lo)]
  · rw [Nat.min_eq_right lo,Nat.min_eq_right (Nat.mul_le_mul_right m lo)]

theorem scale (h p d m : Nat) :
    speed (h*m) (p*m) (d*m) = speed h p d*m := by
  rw [speed,← Nat.mul_assoc 2,← Nat.sub_mul,minMul,minMul,speed]

variable {h p d m : Nat}

theorem rational (pos : 0 < d) (enough : d < speed h p d)
    (more : 0 < m) (r : Nat) :
    let a := speed h p d
    Uniform (h*m) (p*m) r (d*m) (Nat.mul_pos pos more) ↔ a*a*m ≤ r*(a-d) := by
  intro a
  rw [frontier,Feasible,scale]
  rw [and_iff_right (Nat.mul_lt_mul_of_pos_right enough more),← Nat.sub_mul,
    ← Nat.mul_assoc r]
  have eq : a*m*(a*m) = a*a*m*m := by grind
  rw [eq,Nat.mul_le_mul_right_iff more]

theorem exactRate (pos : 0 < d) (enough : d < speed h p d) (r : Nat) :
    let a := speed h p d
    let m := a-d
    Uniform (h*m) (p*m) r (d*m) (Nat.mul_pos pos (Nat.sub_pos_of_lt enough)) ↔ a*a ≤ r := by
  exact (rational pos enough (Nat.sub_pos_of_lt enough) r).trans
    (Nat.mul_le_mul_right_iff (Nat.sub_pos_of_lt enough))

theorem attainable (pos : 0 < d) (enough : d < speed h p d) :
    let a := speed h p d
    let m := a-d
    Uniform (h*m) (p*m) (a*a) (d*m) (Nat.mul_pos pos (Nat.sub_pos_of_lt enough)) :=
  (exactRate pos enough _).mpr (Nat.le_refl _)

end Joint

end RCompress.LZ.Reservation
