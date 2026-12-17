module
public import RCompress.Core.StairCount
public import Mathlib.Data.Nat.Choose.Basic

namespace RCompress.Stair

/-- Independent check of the executable recurrence against mathlib.
    The arithmetic development in StairCount does not use this proof. -/
public theorem binomial (n d : Nat) : volume n d = Nat.choose (n+d) d := by
  induction d with
  | zero => rw [volume,Nat.choose_zero_right]
  | succ d ih =>
    rw [volume,ih,Nat.add_one_mul_choose_eq,Nat.mul_div_cancel _ (Nat.succ_pos _)]
    rw [Nat.add_assoc]

/-- A second derivation that cross-checks the six-layer product
    directly against the descending factorial formula. -/
public theorem closedByChoose (n : Nat) :
    volume n 6 * 720 = (n+6)*(n+5)*(n+4)*(n+3)*(n+2)*(n+1) := by
  rw [binomial]
  have h := Nat.descFactorial_eq_factorial_mul_choose (n+6) 6
  rw [Nat.mul_comm]
  rw [show 720 = Nat.factorial 6 by decide,← h]
  simp only [Nat.descFactorial_succ,Nat.descFactorial_zero]
  simp [Nat.mul_assoc]
  ac_rfl

end RCompress.Stair
