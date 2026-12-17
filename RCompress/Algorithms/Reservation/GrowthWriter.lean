import RCompress.Algorithms.Reservation.GrowthRead

import RCompress.Formats.Deflate.Encode

namespace RCompress.LZ.Reservation
namespace Scheduled
open Buffer

namespace Raw
open RCompress.Deflate

theorem selected {h xs : Bytes} {ts : List Token} {k : Nat} (s : Strategy)
    (batch width : Nat) (ok : Expands Deflate.limits h ts xs) (fit : xs.length ≤ k)
    (tail : Bytes) :
    parse s batch .complete width 32768 h k (Deflate.select xs ts ++ tail) =
      some (xs,tail) :=
  readIff.mpr ⟨fit,_,Deflate.selected_valid ok,rfl⟩

theorem stored {xs : Bytes} {k : Nat} (s : Strategy) (batch width : Nat)
    (fit : xs.length ≤ k) :
    inflate s batch width k (Deflate.store xs) = some xs :=
  exact.mpr ⟨fit,Deflate.store_valid ..⟩

theorem selectedTrip {xs : Bytes} {ts : List Token} {k : Nat} (s : Strategy)
    (batch width : Nat) (ok : Expands Deflate.limits [] ts xs) (fit : xs.length ≤ k) :
    inflate s batch width k (Deflate.select xs ts) = some xs := by
  rw [inflateEq]
  exact Deflate.selected_roundtrip ok fit

end Raw

end Scheduled
end RCompress.LZ.Reservation
