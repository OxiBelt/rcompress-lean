import RCompress.Algorithms.Reservation.MaximumFront

namespace Experiments.NVPeakStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Regret
open RCompress.LZ.Reservation.Regret.Levels
open RCompress.LZ.Reservation.Regret.Levels.Trade
open RCompress.LZ.Reservation.Regret.Levels.Trade.Bits

def run : IO Unit := do
  IO.println "depth,lowerHorizon,upperHorizon,maximum,minimum,outerBound,exhaustiveCount"
  for k in [0,1,2,3,4,7,8,12,15,16,23,24,31,32,62,63,64,127,255] do
    let start := 2^k-1
    let stop := 2^(k+1)-2
    let low := Bits.cardinality start
    let high := Bits.cardinality stop
    unless low == max 1 k && high == 1 do throw <| IO.userError "endpoint"
    let mut checked := 0
    if k ≤ 16 then
      for v in [start:stop+1] do
        let q := Bits.cardinality v
        unless 1 ≤ q && q ≤ low do throw <| IO.userError "extrema"
        checked := checked+1
    IO.println s!"{k},{start},{stop},{low},{high},{max 1 k},{checked}"

end Experiments.NVPeakStudy
