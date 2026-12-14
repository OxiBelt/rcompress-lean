module
import Mathlib.Data.Nat.Choose.Basic

namespace RCompress.Stair

/-- Number of weakly decreasing lists of length d with entries
    in 0…n. Use a multiplicative recurrence for evaluation. -/
@[expose] public def volume (n : Nat) : Nat → Nat
  | 0 => 1
  | d+1 => ((n+d+1) * volume n d)/(d+1)

private theorem binomial (n d : Nat) : volume n d = Nat.choose (n+d) d := by
  induction d with
  | zero => rw [volume,Nat.choose_zero_right]
  | succ d ih =>
    rw [volume,ih,Nat.add_one_mul_choose_eq,Nat.mul_div_cancel _ (Nat.succ_pos _)]
    rw [Nat.add_assoc]

public theorem product (n d : Nat) :
    (n+d+1)*volume n d = volume n (d+1)*(d+1) := by
  rw [binomial,binomial,Nat.add_one_mul_choose_eq,Nat.add_assoc]

public theorem closed (n : Nat) :
    volume n 6 * 720 = (n+6)*(n+5)*(n+4)*(n+3)*(n+2)*(n+1) := by
  rw [binomial]
  have h := Nat.descFactorial_eq_factorial_mul_choose (n+6) 6
  rw [Nat.mul_comm]
  rw [show 720 = Nat.factorial 6 by decide,← h]
  simp only [Nat.descFactorial_succ,Nat.descFactorial_zero]
  simp [Nat.mul_assoc]
  ac_rfl

public theorem empty (n : Nat) : volume n 0 = 1 := by rw [volume]

public theorem one (d : Nat) : volume 0 d = 1 := by rw [binomial,Nat.zero_add,Nat.choose_self]

public theorem positive (n d : Nat) : 0 < volume n d := by
  rw [binomial];exact Nat.choose_pos (Nat.le_add_left ..)

public theorem step (n d : Nat) : volume (n+1) (d+1) = volume (n+1) d + volume n (d+1) := by
  rw [binomial,binomial,binomial,show n+1+(d+1) = (n+1+d)+1 by omega,
    Nat.choose_succ_succ',show n+1+d = n+(d+1) by omega]

end RCompress.Stair
