import RCompress.Algorithms.Reservation.ShiftedPivot

namespace RCompress.LZ.Reservation

namespace Regret

namespace Levels

namespace Trade

namespace Bits

theorem highHalf (v k : Nat) :
    (v+1) >>> (k+1) = 2*((v+1) >>> (k+1+1)) +
      (if (v+1).testBit (k+1) then 1 else 0) := by
  rw [Nat.shiftRight_add (v+1) (k+1) 1]
  have eq : (v+1).testBit (k+1) = decide (((v+1) >>> (k+1))%2 = 1) := by
    rw [Nat.testBit_eq_decide_div_mod_eq,Nat.shiftRight_eq_div_pow]
  rw [eq,Nat.shiftRight_eq_div_pow _ 1,Nat.pow_one]
  simp only [decide_eq_true_eq]
  split <;> omega

theorem move {v k : Nat} (live : k+1 < depth twice v) :
    index v (k+1) = index v k + if (v+1).testBit (k+1) then 0 else 2^k := by
  have low := shifted (by omega : k < depth twice v)
  have high := shifted live
  have half := highHalf v k
  rw [Nat.pow_succ] at high
  rw [half] at low
  split <;> simp_all only [↓reduceIte] <;> grind

theorem jumps {v k : Nat} (live : k+1 < depth twice v) :
    Trade.pivot twice v k < Trade.pivot twice v (k+1) ↔
      (v+1).testBit (k+1) = false := by
  rw [← indexed live,← indexed (by omega : k < depth twice v),move live]
  have := Nat.two_pow_pos k
  cases (v+1).testBit (k+1) <;> simp [*]

end Bits

end Trade

end Levels

end Regret

end RCompress.LZ.Reservation
