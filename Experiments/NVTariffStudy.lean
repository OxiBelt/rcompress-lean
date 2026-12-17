import RCompress.Algorithms.Reservation.PriceIndex

namespace Experiments.NVTariffStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Regret
open RCompress.LZ.Reservation.Regret.Levels
open RCompress.LZ.Reservation.Regret.Levels.Trade
open RCompress.LZ.Reservation.Regret.Levels.Trade.Bits

def run : IO Unit := do
  IO.println "depth,ceiling,positions,emitted,skips,outside"
  for k in [1,2,3,4,7,8,12,15,16,23,24,31,32,62,63,64,127] do
    for v in [2^k-1,2^k,2^(k+1)-2,2^k+2^(k/2)-1] do
      let d := (v+1).log2
      let rows := (List.range d).filterMap (Bits.quote v)
      let beyond := (List.range' d 5).filterMap (Bits.quote v)
      unless rows == Bits.profile v && beyond.isEmpty do throw <| IO.userError "stream"
      IO.println s!"{k},{v},{d},{rows.length},{d-rows.length},{beyond.length}"

end Experiments.NVTariffStudy
