import RCompress.Algorithms.Reservation.Adjoints

namespace RCompress.LZ.Reservation

namespace Regret

namespace Levels

namespace Trade

namespace Bits

theorem upEq (k x : Nat) :
    up twice k x + 2 = (x+2)*2^k := by
  induction k with
  | zero => simp [up]
  | succ k ih =>
    rw [up,Nat.pow_succ,← Nat.mul_assoc,← ih]
    change 2*(up twice k x+1)+2 = _
    omega

theorem downEq {v k : Nat} (le : k ≤ depth twice v) :
    down twice k v + 1 = (v+1) >>> k := by
  induction k generalizing v with
  | zero => simp [down]
  | succ k ih =>
    have live : 0 < v := by
      by_cases z : v = 0
      · subst v;rw [depthZero] at le;omega
      omega
    have next := depthStep twice live
    have eq : twice.parent v + 1 = (v+1)/2 := by dsimp only [twice];omega
    rw [down,ih (by omega),eq,Nat.add_comm k,Nat.shiftRight_add,
      Nat.shiftRight_eq_div_pow (v+1) 1,Nat.pow_one]

end Bits

end Trade

end Levels

end Regret

end RCompress.LZ.Reservation
