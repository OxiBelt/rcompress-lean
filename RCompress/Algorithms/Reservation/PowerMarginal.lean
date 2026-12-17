import RCompress.Algorithms.Reservation.BitPositions

namespace RCompress.LZ.Reservation

namespace Regret

namespace Levels

namespace Trade

namespace Bits

theorem endpoint (x : Nat) :
    fee twice (twice.high x) = twice.high x + fee twice x := by
  rw [stepAll twice (twice.high x),upperParent]

theorem increase (k x : Nat) :
    up twice k (x+1) = up twice k x+2^k := by
  have a := upEq k x
  have b := upEq k (x+1)
  rw [show x+1+2 = x+2+1 by omega,Nat.succ_mul] at b
  omega

theorem higher (k x : Nat) :
    fee twice (up twice k (x+1)) + 2 =
      fee twice (up twice k x) + 2^(k+1) + gain twice x := by
  induction k with
  | zero =>
    rw [up,up,Nat.pow_one]
    have := identity twice x
    omega
  | succ k ih =>
    have step := increase (k+1) x
    rw [up,up] at step
    rw [up,up,endpoint,endpoint,Nat.pow_succ 2 (k+1)]
    omega

theorem jumpPrice {v k : Nat} (live : k+1 < depth twice v)
    (bit : (v+1).testBit (k+1) = false) :
    fee twice (index v (k+1))+1 = fee twice (index v k)+2^(k+1) := by
  have low : k < depth twice v := by omega
  have mem := (exactKeep low).mpr (by simp [keep,bit])
  have known := (Trade.selected.mp mem).2
  rw [Trade.pivot,multiple] at known
  let x := down twice (k+1) v
  have first : gain twice x = 1 := Nat.add_left_cancel known
  have eq : index v k = up twice k x := indexed low
  have next : index v (k+1) = up twice k (x+1) := by rw [move live,bit,eq,increase];rfl
  rw [next,eq]
  have := higher k x
  omega

end Bits

end Trade

end Levels

end Regret

end RCompress.LZ.Reservation
