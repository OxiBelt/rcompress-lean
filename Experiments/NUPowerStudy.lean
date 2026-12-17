import RCompress.Algorithms.Reservation.Adjoints

namespace Experiments.NUPowerStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Regret
open RCompress.LZ.Reservation.Regret.Levels
open RCompress.LZ.Reservation.Regret.Levels.Trade

def run : IO Unit := do
  IO.println "family,step,levels,roundTrips,thresholdPairs,upper,lower"
  for (label,m,s) in [("binary",2,Levels.twice),("linear",1,constantIncrease 0),
      ("linear",7,constantIncrease 6),("linear",31,constantIncrease 30)] do
    for k in [0,1,2,3,5,8,12,15,16,31,64,127] do
      let mut pairs := 0
      for x in [0:258] do
        let hi := up s k x
        unless down s k hi == x && Levels.depth s (down s k x) == Levels.depth s x-k do
          throw <| IO.userError "compose"
        for y in [0,1,2,x,x+1,hi-1,hi,hi+1] do
          unless decide (down s k y ≤ x) == decide (y ≤ hi) do
            throw <| IO.userError "relation"
          pairs := pairs+1
      IO.println s!"{label},{m},{k},258,{pairs},{up s k 257},{down s k 257}"

end Experiments.NUPowerStudy
