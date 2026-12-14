import RCompress.Prefix.SliceRange

namespace RCompress.PrefixCode.Threshold.Slice
open Enumerate

/-- One remaining population makes the child sizes increase by two
    until the budget binds. Then they decrease by one. Sum the ramp
    as a square and the tail as a doubled trapezoid. -/
def tail (b h t : Nat) := t * (2*(b-h)+3-t)
def twice (b x : Nat) :=
  let h := min x (b/3+1)
  2*(h*h) + tail b h (x-h)
def ramp (b x : Nat) := twice b x / 2

theorem units (p b : Nat) : count 0 p b = 1 := rfl

theorem last (b x : Nat) : price 0 b x = x := by
  induction x with
  | zero => rfl
  | succ x ih =>
    unfold price at *
    rw [prefixSum,ih,units]

theorem one (p b : Nat) : count 1 p b = min b (2*p)+1 := last b _

theorem grow {b h t : Nat} (le : h+t ≤ b) :
    tail b h (t+1) = tail b h t + 2*(b-(h+t)+1) := by
  have prev : 2*(b-h)+3-t = (2*(b-h)+3-(t+1))+1 := by omega
  rw [tail,tail,Nat.succ_mul,prev,Nat.mul_succ]
  omega

theorem square {b x : Nat} (le : x ≤ b/3+1) :
    twice b x = 2*(x*x) := by
  simp [twice,Nat.min_eq_left le,tail]

theorem sum {b x : Nat} (le : x ≤ b+1) : twice b x = 2 * price 1 b x := by
  induction x with
  | zero => rw [square (by omega)]; rfl
  | succ x ih =>
    have prev := ih (by omega)
    have update : price 1 b (x+1) = price 1 b x + (min (b-x) (2*x) + 1) := by
      unfold price
      rw [prefixSum,one]
    rw [update,Nat.mul_add,← prev]
    by_cases small : x ≤ b/3
    · rw [square (by omega),square (by omega),Nat.min_eq_right (by omega : 2*x ≤ b-x),
        Nat.succ_mul x (x+1),Nat.mul_succ x x]
      omega
    · let h := b/3+1
      have ge : h ≤ x := by unfold h; omega
      simp only [twice]
      rw [Nat.min_eq_right (by omega : h ≤ x+1),Nat.min_eq_right ge,
        show x+1-h = x-h+1 by omega,grow (by omega : h+(x-h) ≤ b),
        Nat.min_eq_left (by omega : b-x ≤ 2*x)]
      omega

theorem two {b x : Nat} (le : x ≤ b+1) : ramp b x = price 1 b x := by
  rw [ramp,sum le,Nat.mul_div_cancel_left _ (by decide)]

end RCompress.PrefixCode.Threshold.Slice
