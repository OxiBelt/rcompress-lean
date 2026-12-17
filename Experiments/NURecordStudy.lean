import RCompress.Algorithms.Reservation.JumpImages

namespace Experiments.NURecordStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Regret
open RCompress.LZ.Reservation.Regret.Levels
open RCompress.LZ.Reservation.Regret.Levels.Trade

def run : IO Unit := do
  IO.println "profile,step,levels,query,eligible,first,last"
  for (label,m,s) in [("double",2,Levels.twice),("linear",1,constantIncrease 0),
      ("linear",3,constantIncrease 2),("linear",15,constantIncrease 14)] do
    let prices := (Array.range 1024).map (gain s)
    for k in [0,1,2,3,4,5,6,7,8,9,10,16,31,32,63,64,127] do
      let mut count := 0
      let mut first := none
      let mut last := 0
      for x in [0:1024] do
        let j := down s k x
        let y := up s k j
        let eligible := decide (k+1 ≤ prices[x]!)
        unless eligible == (y == x) do throw <| IO.userError "jump"
        if eligible then
          unless prices[x]! == k+prices[j]! do throw <| IO.userError "decomposition"
          count := count+1
          if first.isNone then first := some x
          last := x
      IO.println s!"{label},{m},{k},1024,{count},{first.getD 1024},{last}"

end Experiments.NURecordStudy
