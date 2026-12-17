import RCompress.Algorithms.Reservation.ClosedCount
import RCompress.Algorithms.Reservation.BinaryControls

namespace RCompress.LZ.Reservation

namespace Regret

namespace Levels

namespace Trade

namespace Bits

theorem maximum (k : Nat) (live : 0 < k) :
    (Trade.frontier twice (2^k-1)).length = k := by
  have low := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ k from live)
  have good : 2 ≤ 2^k := low
  have even : (2^k)%2 = 0 := by
    cases k with
    | zero => omega
    | succ k => rw [Nat.pow_succ,Nat.mul_mod_left]
  rw [exactSize,cardinality,ite_eq_right (by omega),Nat.sub_add_cancel (by omega),
    Nat.log2_two_pow,Inverse.Binary.oneBit,even]
  omega

theorem lastOne (k : Nat) : (Trade.frontier twice (2^(k+1)-2)).length = 1 := by
  cases k with
  | zero => rfl
  | succ k =>
    let n := k+1
    have pos := Nat.two_pow_pos k
    have cap : 2 ≤ 2^n := by unfold n;rw [Nat.pow_succ];omega
    have len : (2^(n+1)-1).log2 = n := by
      have hi := Nat.pow_succ 2 n
      have nz : 2^(n+1)-1 ≠ 0 := by omega
      apply Nat.le_antisymm
      · exact Nat.le_of_lt_succ ((Nat.log2_lt nz).mpr (by omega))
      · exact Nat.le_of_not_gt (fun bad => by
          have := (Nat.log2_lt nz).mp bad
          omega)
    have cnt : Inverse.Binary.ones (2^(n+1)-1) = n+1 := by
      rw [Inverse.Binary.ones,len]
      have eq := List.countP_eq_length.mpr
        (show ∀ i ∈ List.range (n+1), (2^(n+1)-1 : Nat).testBit i by
          intro i mem
          rw [Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
          exact List.mem_range.mp mem)
      rwa [List.length_range] at eq
    change (Trade.frontier twice (2^(n+1)-2)).length = 1
    have hi := Nat.pow_succ 2 n
    rw [exactSize,cardinality,ite_eq_right (by omega),
      show 2^(n+1)-2+1 = 2^(n+1)-1 by omega,len,cnt]
    omega

end Bits

end Trade

end Levels

end Regret

end RCompress.LZ.Reservation
