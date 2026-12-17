import RCompress.Algorithms.Checkpoint.Variable.SuccessWidth

namespace RCompress.LZ.Checkpoint.Variable
open Credit

theorem surcharge {ts : List Token} {n r : Nat}
    (long : max (Credit.bill ts).seed (residual r ts) ≤ n) :
    bitCount r ts = bits n r ts + if (Credit.bill ts).seed < residual r ts then 1 else 0 := by
  unfold bitCount
  dsimp only
  split
  next small =>
    have same : live (Credit.bill ts).seed r ts = live n r ts := by unfold live;omega
    rw [ite_eq_right (by omega : ¬(Credit.bill ts).seed < residual r ts),Nat.add_zero,
      bits,bits,addresses,addresses,same]
  next large =>
    have read : live n r ts = residual r ts := Nat.min_eq_right (by omega)
    rw [bits,dense (by rw [read];omega),List.length_range,read,
      ite_eq_left (by omega : (Credit.bill ts).seed < residual r ts)]

theorem sparseStates {ts : List Token} {r : Nat}
    (short : residual r ts ≤ (Credit.bill ts).seed) :
    capacity r ts = 2^bitCount r ts := by simp [capacity,bitCount,short]

theorem denseRoom {ts : List Token} {r : Nat}
    (large : (Credit.bill ts).seed < residual r ts) :
    capacity r ts + 1 ≤ 2^bitCount r ts := by
  have x := (bounds (Credit.bill ts).seed (residual r ts-(Credit.bill ts).seed)).2.1
  rw [Nat.add_sub_of_le (Nat.le_of_lt large),radix] at x
  have gt := Nat.not_le_of_gt large
  simpa only [capacity,bitCount,ite_eq_right gt,Nat.pow_succ,Nat.mul_comm 2] using x

end RCompress.LZ.Checkpoint.Variable
