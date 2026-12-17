import RCompress.Algorithms.Reservation.ScaledGap

namespace RCompress.LZ.Reservation

namespace Joint

theorem rise {s x y d r : Nat} (larger : x < y) (upper : y ≤ 3*x)
    (paid : (s+y)*d ≤ r*(x+1)) (scale : 12*r*d ≤ x)
    (certificate : r*x*(y*d)+x*x ≤ y*d*(y*d)+r*d*x*x+3*r*d*x) :
    6*d*d*s*y + x*y ≤ 6*d*d*(s+y)*x := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt larger)
  have work := Nat.mul_le_mul_right (b*d) paid
  have small := Nat.mul_le_mul_left (r*d) upper
  have high := Nat.mul_le_mul_right x scale
  have extra := Nat.mul_le_mul_left x upper
  grind

variable {h p r d x y s : Nat}

theorem potential (pos : 0 < d) (failed : Short h p r d)
    (allowed : Can (ratio h p r d pos) x s y) (large : 12*r*d ≤ x) :
    0 < x ∧ 6*d*d*s*y + x*y ≤ 6*d*d*(s+y)*x := by
  have bound := ceiling pos failed allowed
  have cap := Nat.le_of_lt (constrained pos failed)
  obtain ⟨good,up⟩ := space pos failed.1 cap bound large
  have quad := quadratic (gap pos failed).1 (gap pos failed).2 bound
  have work := ((meets ..).mp allowed.2).2.2
  exact ⟨good,rise allowed.1 up work large quad⟩

theorem progresses {i : Nat} (pos : 0 < d) (failed : Short h p r d)
    (allowed : Can (ratio h p r d pos) x s y) (large : 12*r*d ≤ x)
    (index : i*x ≤ 6*d*d*s) : (i+1)*y ≤ 6*d*d*(s+y) := by
  obtain ⟨positive,moves⟩ := potential pos failed allowed large
  have le := Nat.mul_le_mul_right y index
  apply Nat.le_of_mul_le_mul_right _ positive
  grind

end Joint

end RCompress.LZ.Reservation
