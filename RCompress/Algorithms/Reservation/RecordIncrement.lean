import RCompress.Algorithms.Reservation.LastOfLevel
import RCompress.Algorithms.Reservation.CostIncrements

namespace RCompress.LZ.Reservation

namespace Regret

namespace Levels

/-- The first capacity requiring one more event attains the entire
    increase bound. This need not hold elsewhere in that level. -/
theorem record (s : Shape) (k : Nat) :
    fee s (edge s k + 1) = fee s (edge s k) + (k+1) := by
  induction k with
  | zero =>
    have low := smaller s (Nat.succ_pos 0)
    have z : s.parent (0+1) = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ low)
    rw [edge,feeStep s (Nat.succ_pos _),z,feeZero]
  | succ k ih =>
    have pos : 0 < s.high (edge s k) := Nat.lt_of_le_of_lt (Nat.zero_le _) (s.grows _)
    rw [edge,feeStep s (Nat.succ_pos _),nextParent,feeStep s pos,upperParent,ih]
    omega

theorem newLevel (s : Shape) (k : Nat) : depth s (edge s k+1) = k+1 := by
  have next : edge s k < edge s (k+1) := s.grows _
  have hi := (depthIff s _ (k+1)).mpr (show edge s k+1 ≤ edge s (k+1) from next)
  have lo : ¬ depth s (edge s k+1) ≤ k := by
    rw [depthIff]
    omega
  omega

theorem beforeRecord (s : Shape) {k n : Nat} (earlier : n < edge s k) :
    fee s (n+1) ≤ fee s n+k := by
  have depthBound := (depthIff s _ k).mpr (show n+1 ≤ edge s k from earlier)
  exact Nat.le_trans (increment s n) (Nat.add_le_add_left depthBound _)

end Levels

end Regret

end RCompress.LZ.Reservation
