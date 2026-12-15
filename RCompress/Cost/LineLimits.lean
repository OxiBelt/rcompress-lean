import RCompress.Algorithms.CountLine

namespace RCompress.Deflate.Describe.Line

variable {a : Row}

theorem low_ok (wide : 3 ≤ a.span) (low : a.need ≤ a.room)
    (d : 0 < a.direct) (r : 0 < a.repeatFee) : Fits a (narrow a (whole a)) := by
  have paid := (ends wide).1
  have fit := Nat.mul_le_mul_right (whole a) wide
  simp only [Fits,narrow];omega

theorem high_ok (wide : 3 ≤ a.span) (r : 0 < a.repeatFee) :
    Fits a (narrow a (ceiling a)) ↔ 3*ceiling a ≤ a.room := by
  have large := upper wide
  simp [Fits,narrow,Nat.sub_eq_zero_of_le large,large,r]

theorem tie (wide : 3 ≤ a.span) :
    charge a (narrow a (ceiling a)) < charge a (narrow a (whole a)) ↔
      a.repeatFee < a.need % a.span * a.direct := by
  have full := upper wide
  have rem : a.need - a.span*whole a = a.need % a.span := by have := exact a;omega
  simp only [charge,narrow,Nat.sub_eq_zero_of_le full,rem,Nat.zero_mul,Nat.zero_add]
  unfold ceiling
  split
  next even => rw [even,Nat.zero_mul];simp
  next => rw [Nat.add_mul,Nat.one_mul];omega

theorem operations (a : Row) : (candidates a).length ≤ 3 := List.length_filter_le ..

theorem full_room {a : Row} (wide : 6 ≤ a.span) (low : a.need ≤ a.room) :
    3*ceiling a ≤ a.room ↔ a.need = 0 ∨ 3 ≤ a.room := by
  have cap := upper (by omega : 3 ≤ a.span)
  have reach := (ends (by omega : 3 ≤ a.span)).1
  have n := Nat.mul_le_mul_right (whole a) wide
  by_cases z : ceiling a = 0
  · rw [z,Nat.mul_zero] at cap
    omega
  have large : 0 < a.need := by
    by_cases zero : a.need = 0
    · have small := below (by omega : 3 ≤ a.span) (k := 0) (by omega)
      omega
    · omega
  have up : ceiling a ≤ whole a+1 := by unfold ceiling;split <;> omega
  omega

end RCompress.Deflate.Describe.Line
