import RCompress.Algorithms.Reservation.ShiftedPivot
import RCompress.Algorithms.Reservation.ConstrainedOptimum
import RCompress.Algorithms.Reservation.ClosedMinimax
import RCompress.Algorithms.Reservation.BinaryPrice

namespace RCompress.LZ.Reservation

namespace Regret

namespace Levels

namespace Trade

namespace Bits

/-- Parent of the cheapest admissible solution. This also accepts
    noncanonical thresholds inside a group of equal parents. -/
def lookup (v g : Nat) :=
  if v = 0 then some 0
  else
    let k := Trade.target v g
    if k < (v+1).log2 then some (index v k) else none

def restore (v j : Nat) : List Nat :=
  if v = 0 then [] else v::Inverse.Binary.schedule j

theorem lookupEq (v g : Nat) :
    (lookup v g).map (restore v) = solveLimit twice v g := by
  simp only [lookup,solveLimit,← Levels.count v]
  split
  next z => simp [restore,z]
  next ne =>
    split
    next live =>
      simp only [Option.map_some,restore,ite_eq_right ne,indexed live,candidate,original]
    next => rfl

theorem refused (v g : Nat) :
    lookup v g = none ↔ g < v-(v+1).log2 := by
  rw [← Option.map_eq_none_iff (f := restore v),lookupEq,Trade.refusal,Levels.count]

theorem solves {v g j : Nat} (hit : lookup v g = some j) :
    Cheapest (fixed 2 3 4) v g (restore v j) := by
  apply (correctLimit binary).mp
  rw [← lookupEq,hit];rfl

theorem total {v g j : Nat} (hit : lookup v g = some j) :
    (restore v j).sum = v+Inverse.Binary.price j := by
  rw [restore,← Inverse.Binary.value]
  split
  next z =>
    subst v
    have eq : j = 0 := by simpa [lookup,eq_comm] using hit
    subst j
    rfl
  next => rw [List.sum_cons]

end Bits

end Trade

end Levels

end Regret

end RCompress.LZ.Reservation
