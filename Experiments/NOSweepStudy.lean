import RCompress.Algorithms.Reservation.Twice
import RCompress.Algorithms.Reservation.BinaryControls

namespace Experiments.NOSweepStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Inverse

def run : IO Unit := do
  IO.println "k,v,events,bill,ones,replacementSavings,powerEvents,powerWrites,first,last"
  for k in [1,2,3,4,7,8,12,15,16,17,20,23,24,30,31,32,62,63,64,127] do
    for v in [2^k-1,2^k] do
      let d := Binary.depth v
      let exactFee := Binary.price v
      let xs := Binary.schedule v
      let base := doubling v
      let edge := if v == 2^k then 1 else 0
      unless d == k && exactFee+k+edge == 2*v && xs.sum == exactFee &&
          xs.length == d && base.sum ≥ exactFee do throw <| IO.userError "power"
      let first := (Binary.event v 0).getD 0
      let last := (Binary.event v (k-1)).getD 0
      IO.println s!"{k},{v},{d},{exactFee},{Binary.ones (v+1)},{base.sum-exactFee},{base.length},{base.sum},{first},{last}"

end Experiments.NOSweepStudy
