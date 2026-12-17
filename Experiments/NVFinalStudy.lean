import RCompress.Algorithms.Reservation.LinearPrices

namespace Experiments.NVFinalStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Regret
open RCompress.LZ.Reservation.Regret.Levels
open RCompress.LZ.Reservation.Regret.Levels.Trade
open RCompress.LZ.Reservation.Regret.Levels.Trade.Bits

def run : IO Unit := do
  IO.println "v,k,points,firstParent,lastParent,lowestCost,highestCost,minimumLoss,maximumLoss"
  for k in [0,1,2,3,4,5,6,7,8,12,15,16,23,24,32,62,63,64,127] do
    for v in [2^k-1,2^k,2^k+1,2^k+2^(k/2),2^(k+1)-2] do
      let all := Bits.profile v
      unless all == Trade.points Levels.twice v && all.length == Bits.cardinality v do
        throw <| IO.userError "profile"
      let some low := all.head? | throw <| IO.userError "empty"
      let some high := all.getLast? | throw <| IO.userError "empty"
      IO.println s!"{v},{k},{all.length},{low.parent},{high.parent},{low.writes},{high.writes},{high.excess},{low.excess}"

end Experiments.NVFinalStudy
