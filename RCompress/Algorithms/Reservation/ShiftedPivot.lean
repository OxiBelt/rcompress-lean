import RCompress.Algorithms.Reservation.FirstQualifying
import RCompress.Algorithms.Reservation.GrowthShifts

namespace RCompress.LZ.Reservation

namespace Regret

namespace Levels

namespace Trade

namespace Bits

/-- Parent for the k-th threshold, valid at k < log₂(v+1). -/
def index (v k : Nat) := ((((v+1) >>> (k+1))+1) <<< k)-2

theorem indexed {v k : Nat} (live : k < depth twice v) :
    index v k = Trade.pivot twice v k := by
  have high := upEq k (down twice (k+1) v)
  have low := downEq (show k+1 ≤ depth twice v from live)
  rw [index,Nat.shiftLeft_eq,← low]
  rw [show down twice (k+1) v+1+1 = down twice (k+1) v+2 by omega,← high]
  rw [Trade.pivot,Nat.add_sub_cancel]

theorem shifted {v k : Nat} (live : k < depth twice v) :
    index v k+2 = (((v+1) >>> (k+1))+1)*2^k := by
  rw [indexed live,Trade.pivot,upEq,← downEq (show k+1 ≤ depth twice v from live)]

end Bits

end Trade

end Levels

end Regret

end RCompress.LZ.Reservation
