import RCompress.Algorithms.Reservation.MovingPrices
import RCompress.Algorithms.Reservation.CompletePolicies
import RCompress.Algorithms.Reservation.ClosedMinimax

namespace RCompress.LZ.Reservation

namespace Regret

namespace Levels

namespace Trade

namespace Bits

theorem representative {s : Shape} {v k : Nat} (live : k < depth s v) :
    k ∈ cuts s v ↔ k+1 = depth s v ∨
      Trade.pivot s v k < Trade.pivot s v (k+1) := by
  rw [Trade.selected,and_iff_right live]
  have lo := (qualified s v k).2
  have hi := Nat.le_trans (limits s (Trade.pivot s v k)).2
    (depthMono s (show Trade.pivot s v k+1 ≤ v from (bounds s live).2.1))
  have le := Trade.monotone s v (by omega : k ≤ k+1)
  have eq := plateau s v (by omega : k ≤ k+1)
  omega

def keep (v k : Nat) :=
  (k+1 == (v+1).log2) || !(v+1).testBit (k+1)

theorem exactKeep {v k : Nat} (live : k < depth twice v) :
    k ∈ cuts twice v ↔ keep v k := by
  rw [representative live,keep,Bool.or_eq_true,beq_iff_eq,Bool.not_eq_true']
  rw [← Levels.count]
  by_cases last : k+1 = depth twice v
  · simp only [last,true_or]
  · rw [jumps (by omega : k+1 < depth twice v)]

end Bits

end Trade

end Levels

end Regret

end RCompress.LZ.Reservation
