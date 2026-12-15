import RCompress.Cost.LineLimits

namespace RCompress.Deflate.Describe.Line

def basic (a : Row) :=
  a.repeatFee = 0 ∨ (0 < a.direct ∧ a.span*a.direct ≤ a.repeatFee)

instance (a : Row) : Decidable (basic a) := by unfold basic;infer_instance

def round (a : Row) :=
  3*ceiling a ≤ a.room ∧ (a.direct = 0 ∨ a.repeatFee < a.need%a.span * a.direct)

instance (a : Row) : Decidable (round a) := by unfold round;infer_instance

def count (a : Row) := if basic a then 0 else if round a then ceiling a else whole a
def formula (a : Row) := narrow a (count a)

variable {a : Row} {z : Pick}

theorem basic_ok (ok : Fits a z) (low : a.need ≤ a.room) (use : basic a) :
    Fits a (narrow a 0) ∧ charge a (narrow a 0) ≤ charge a z := by
  rcases use with miss|⟨direct,le⟩
  · have none : z.repeats = 0 := by have := ok.2.2.2;omega
    have cheaper := trim ok
    rwa [none] at cheaper
  · exact singles ok low direct le

theorem under (wide : 3 ≤ a.span) (ok : Fits a z) (low : a.need ≤ a.room)
    (left : a.span*z.repeats < a.need) (other : ¬basic a) :
    Fits a (formula a) ∧ charge a (formula a) ≤ charge a z := by
  have d : 0 < a.direct := by have := ok.1;have := ok.2.2.1;omega
  have active := Nat.pos_of_ne_zero (fun eq => other (.inl eq))
  have cheap : a.repeatFee ≤ a.span*a.direct :=
    Nat.le_of_lt (Nat.lt_of_not_ge (fun h => other (.inr ⟨d,h⟩)))
  have lower := segment wide ok low left active cheap
  rw [formula,count,ite_eq_right other]
  split
  next hi =>
    have excess := hi.2.resolve_left (Nat.ne_of_gt d)
    exact ⟨(high_ok wide active).mpr hi.1,Nat.le_trans (Nat.le_of_lt ((tie wide).mpr excess)) lower.2⟩
  next => exact lower

theorem overfull (wide : 3 ≤ a.span) (ok : Fits a z) (low : a.need ≤ a.room)
    (rightSide : a.need ≤ a.span*z.repeats) (other : ¬basic a) :
    Fits a (formula a) ∧ charge a (formula a) ≤ charge a z := by
  have active := Nat.pos_of_ne_zero (fun eq => other (.inl eq))
  have hi := right wide ok rightSide
  rw [formula,count,ite_eq_right other]
  split
  next => exact hi
  next floor =>
    have no : ¬(a.direct = 0 ∨ a.repeatFee < a.need%a.span * a.direct) :=
      fun h => floor ⟨(high_ok wide active).mp hi.1,h⟩
    have d := Nat.pos_of_ne_zero (fun h => no (Or.inl h))
    refine ⟨low_ok wide low d active,Nat.le_trans (Nat.le_of_not_gt ?_) hi.2⟩
    exact fun lt => no (Or.inr ((tie wide).mp lt))

end RCompress.Deflate.Describe.Line
