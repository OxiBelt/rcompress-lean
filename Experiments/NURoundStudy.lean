import RCompress.Algorithms.Reservation.FirstQualifying

namespace Experiments.NURoundStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Regret
open RCompress.LZ.Reservation.Regret.Levels
open RCompress.LZ.Reservation.Regret.Levels.Trade

def run : IO Unit := do
  IO.println "profile,step,levels,maxCeiling,queries,distinct,flat,checkedEarlier"
  for (label,m,s) in [("double",2,Levels.twice),("linear",1,constantIncrease 0),
      ("linear",3,constantIncrease 2),("linear",17,constantIncrease 16)] do
    let g := (Array.range 2049).map (gain s)
    for k in [0,1,2,3,4,5,6,7,8] do
      let mut previous := none
      let mut changes := 0
      let mut tested := 0
      for v in [1:513] do
        let j := Trade.pivot s v k
        unless s.parent v ≤ j && k+1 ≤ g[j]! do throw <| IO.userError "admission"
        for x in [s.parent v:j] do
          unless g[x]! < k+1 do throw <| IO.userError "earlier"
          tested := tested+1
        if previous != some j then changes := changes+1
        previous := some j
      IO.println s!"{label},{m},{k},512,512,{changes},{512-changes},{tested}"

end Experiments.NURoundStudy
