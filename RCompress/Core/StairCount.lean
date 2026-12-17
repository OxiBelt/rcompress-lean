module
import Std

namespace RCompress.Stair

/-- Number of weakly decreasing lists of length d with entries
    in 0…n. Use a multiplicative recurrence for evaluation. -/
@[expose] public def volume (n : Nat) : Nat → Nat
  | 0 => 1
  | d+1 => ((n+d+1) * volume n d)/(d+1)

/-- Moving the leading bound to the next row will supply divisibility
    in the next column. The proof uses only natural arithmetic. -/
private def Adjacent (d : Nat) :=
  ∀ n, (n+1) * volume (n+1) d = (n+d+1) * volume n d

private theorem column (d : Nat) (prev : Adjacent d) (n : Nat) :
    (n+d+1)*volume n d = volume n (d+1)*(d+1) := by
  induction n with
  | zero =>
    rw [volume,Nat.zero_add,Nat.mul_div_cancel_left _ (Nat.succ_pos _),Nat.mul_comm]
  | succ n ih =>
    have same := prev n
    have eq : (n+1+d+1)*volume (n+1) d =
        (volume (n+1) d + volume n (d+1)) * (d+1) := by grind
    rw [volume,eq,Nat.mul_div_cancel _ (Nat.succ_pos _)]

private theorem adjacent (d : Nat) : Adjacent d := by
  induction d with
  | zero => intro n;simp [volume]
  | succ d ih =>
    intro n
    apply Nat.eq_of_mul_eq_mul_right (Nat.succ_pos d)
    rw [Nat.mul_assoc,← column d ih,Nat.mul_assoc (n+(d+1)+1),← column d ih]
    have same := ih n
    have mul := congrArg (fun t => (n+d+2)*t) same
    grind

public theorem product (n d : Nat) :
    (n+d+1)*volume n d = volume n (d+1)*(d+1) :=
  column d (adjacent d) n

public theorem closed (n : Nat) :
    volume n 6 * 720 = (n+6)*(n+5)*(n+4)*(n+3)*(n+2)*(n+1) := by
  have a := product n 0
  have b := product n 1
  have c := product n 2
  have f := product n 3
  have g := product n 4
  have k := product n 5
  rw [volume] at a
  grind

public theorem empty (n : Nat) : volume n 0 = 1 := by rw [volume]

public theorem one (d : Nat) : volume 0 d = 1 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [volume,ih,Nat.mul_one,Nat.zero_add,Nat.div_self (Nat.succ_pos _)]

public theorem step (n d : Nat) : volume (n+1) (d+1) = volume (n+1) d + volume n (d+1) := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.succ_pos d)
  rw [Nat.add_mul (volume (n+1) d),← product,← product]
  have := adjacent d n
  grind

public theorem positive (n d : Nat) : 0 < volume n d := by
  induction d with
  | zero => exact Nat.zero_lt_one
  | succ d ih =>
    cases n with
    | zero => rw [one];decide
    | succ n => rw [step];omega

end RCompress.Stair
