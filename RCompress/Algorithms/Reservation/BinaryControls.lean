import RCompress.Algorithms.Reservation.BinaryPrice
import RCompress.Algorithms.Reservation.PowerSchedule

namespace RCompress.LZ.Reservation

namespace Inverse

namespace Binary

theorem oneBit (k : Nat) : ones (2^k) = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have pos := Nat.two_pow_pos k
    rw [Nat.pow_succ,halfOnes _ (by omega),Nat.mul_div_cancel _ (by decide : 0 < 2),
      Nat.mul_mod_left,ih]

theorem below (k : Nat) :
    depth (2^k-1) = k ∧ price (2^k-1)+k = 2*(2^k-1) := by
  have pos := Nat.two_pow_pos k
  have less := invoice (2^k-1)
  have eq : depth (2^k-1) = k := by
    rw [depth,Nat.sub_add_cancel pos,Nat.log2_two_pow]
  rw [eq,Nat.sub_add_cancel pos,oneBit,value] at less
  exact ⟨eq,by omega⟩

theorem boundary {k : Nat} (pos : 0 < k) :
    depth (2^k) = k ∧ price (2^k)+k+1 = 2*(2^k) := by
  cases k with
  | zero => omega
  | succ k =>
    have x := Nat.two_pow_pos k
    have two : 2 ≤ 2^(k+1)+1 := by rw [Nat.pow_succ];omega
    have half : (2^(k+1)+1)/2 = 2^k := by rw [Nat.pow_succ];omega
    have odd : (2^(k+1)+1)%2 = 1 := by rw [Nat.pow_succ];omega
    have len : depth (2^(k+1)) = k+1 := by rw [depth,logHalf two,half,Nat.log2_two_pow]
    have eq := invoice (2^(k+1))
    rw [value,halfOnes _ two,half,oneBit,odd,len] at eq
    exact ⟨len,by omega⟩

theorem deflate : price 32768 = 65520 ∧ depth 32768 = 15 := by decide
theorem http : price 8388608 = 16777192 ∧ depth 8388608 = 23 := by decide

end Binary

end Inverse

end RCompress.LZ.Reservation
