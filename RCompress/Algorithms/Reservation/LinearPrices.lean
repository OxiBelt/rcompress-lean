import RCompress.Algorithms.Reservation.ClosedCount
import RCompress.Algorithms.Reservation.RegretFrontier
import RCompress.Algorithms.Reservation.BinaryPrice

namespace RCompress.LZ.Reservation

namespace Regret

namespace Levels

namespace Trade

namespace Bits

/-- All coordinates of a retained frontier point, without walking a
    reservation chain. The caller supplies a retained index k. -/
def atIndex (v k : Nat) : Point :=
  let j := index v k
  ⟨j,v+Inverse.Binary.price j,v-(k+1)⟩

def profile (v : Nat) : List Point :=
  if v = 0 then [⟨0,0,0⟩] else (positions v).map (atIndex v)

theorem field {v k : Nat} (live : k ∈ positions v) :
    atIndex v k = describe twice v (Trade.pivot twice v k) := by
  rw [positionsEq] at live
  have bounds := Trade.selected.mp live
  rw [atIndex,indexed bounds.1,describe,bounds.2,Levels.fee,original,Inverse.Binary.value]

theorem all (v : Nat) : profile v = points twice v := by
  rw [profile,points]
  split
  next => rfl
  next =>
    rw [← positionsEq]
    apply List.map_congr_left
    exact fun _ live => field live

theorem length (v : Nat) : (profile v).length = cardinality v := by
  rw [all,describeEq binary,List.length_map,exactSize]

theorem sound {q : Point} {v : Nat} :
    q ∈ profile v ↔ ∃ xs, Efficient (fixed 2 3 4) v xs ∧ observe (fixed 2 3 4) v xs = q := by
  rw [all,described binary]

end Bits

end Trade

end Levels

end Regret

end RCompress.LZ.Reservation
