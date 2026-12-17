import RCompress.Algorithms.Reservation.LastInvoice
import RCompress.Algorithms.Reservation.InverseDepth

namespace RCompress.LZ.Reservation

namespace Inverse

def exponent (c b : Nat) := 2*(c+2*b+1)

def obstruction (a r d : Nat) := 2^exponent (a*r*(a-d)) (a*d*(a+d))

theorem beyond (c b : Nat) : c+(exponent c b+1)*b < 2^exponent c b := by
  let n := c+2*b+1
  have le : n+1 ≤ 2^n := Nat.lt_two_pow_self
  have eq : exponent c b = n+n := Nat.two_mul n
  rw [eq,Nat.pow_add]
  apply Nat.lt_of_lt_of_le _ (Nat.mul_le_mul le le)
  have pen : n*n = n*c + (n+n)*b + n := by unfold n;grind
  rw [Nat.add_mul (n+n),Nat.one_mul,Nat.add_mul n 1,Nat.mul_add n n,
    Nat.mul_one,Nat.one_mul]
  omega

theorem defeats {h p r d : Nat} (pos : 0 < d)
    (high : 2*d ≤ factor h p d) (short : r*(factor h p d-d) < factor h p d*factor h p d) :
    let v := obstruction (factor h p d) r d
    ¬Valid (ratio h p r d pos) v (path h p d v) := by
  intro v ok
  let a := factor h p d
  let c := a*r*(a-d)
  let b := a*d*(a+d)
  have depth := binary pos high (show v < 2^(exponent c b+1) from
    Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
  have small : v ≤ c+(exponent c b+1)*b :=
    Nat.le_trans (limit pos (by omega) short ok)
      (Nat.add_le_add_left (Nat.mul_le_mul_right b depth) c)
  exact Nat.not_le_of_gt (beyond c b) small

end Inverse

end RCompress.LZ.Reservation
