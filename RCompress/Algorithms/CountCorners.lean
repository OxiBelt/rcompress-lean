import RCompress.Spec.TwoTerms

namespace RCompress.Deflate.Describe.Line

variable {a : Row} {k : Nat} {z : Pick}

theorem right (wide : 3 ≤ a.span) (ok : Fits a z) (enough : a.need ≤ a.span*z.repeats) :
    Fits a (narrow a (ceiling a)) ∧ charge a (narrow a (ceiling a)) ≤ charge a z := by
  have cap := upper wide
  have le := below wide enough
  have cheaper := Nat.mul_le_mul_right a.repeatFee le
  unfold Fits at ok
  simp only [Fits,narrow,charge,Nat.sub_eq_zero_of_le cap,Nat.zero_mul]
  refine ⟨⟨by omega,by omega,Or.inl trivial,by omega⟩,by omega⟩

theorem singles (ok : Fits a z) (low : a.need ≤ a.room)
    (active : 0 < a.direct) (expensive : a.span*a.direct ≤ a.repeatFee) :
    Fits a (narrow a 0) ∧ charge a (narrow a 0) ≤ charge a z := by
  have h := Nat.mul_le_mul_right a.direct ok.1
  have pass := Nat.mul_le_mul_left z.repeats expensive
  rw [Nat.add_mul,Nat.mul_comm a.span z.repeats,Nat.mul_assoc] at h
  simp [narrow,Fits,charge,low,active];omega

theorem segment (wide : 3 ≤ a.span) (ok : Fits a z) (low : a.need ≤ a.room)
    (lt : a.span*z.repeats < a.need) (active : 0 < a.repeatFee)
    (cheap : a.repeatFee ≤ a.span*a.direct) :
    Fits a (narrow a (whole a)) ∧ charge a (narrow a (whole a)) ≤ charge a z := by
  have cap := (ends wide).1
  have space := Nat.mul_le_mul_right (whole a) wide
  have sd := ok.2.2.1
  have sr := ok.2.2.2
  have fill := ok.1
  constructor
  · simp only [Fits,narrow];omega
  · have le := over wide lt
    have x := Nat.mul_le_mul_left (whole a-z.repeats) cheap
    have eq : (whole a-z.repeats)*a.span ≤ z.singles-(a.need-a.span*whole a) := by
      rw [Nat.mul_comm,Nat.mul_sub];omega
    have y := Nat.mul_le_mul_right a.direct eq
    rw [Nat.mul_assoc,Nat.sub_mul z.singles] at y
    rw [Nat.sub_mul] at x
    have old := Nat.mul_le_mul_left a.span le
    have fee := Nat.mul_le_mul_right a.direct (show a.need-a.span*whole a ≤ z.singles by omega)
    have direct := Nat.mul_le_mul_right a.repeatFee le
    simp only [charge,narrow]
    omega

end RCompress.Deflate.Describe.Line
