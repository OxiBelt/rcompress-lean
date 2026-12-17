import RCompress.Algorithms.Reservation.ExactPlanner
import RCompress.Algorithms.Reservation.PriceConstraints
import RCompress.Algorithms.Reservation.ConstrainedOptimum

namespace Experiments.NUPlanStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Regret
open RCompress.LZ.Reservation.Regret.Levels
open RCompress.LZ.Reservation.Regret.Levels.Trade

def run : IO Unit := do
  IO.println "v,queries,success,impossible,tableChecked,uniqueParents"
  let s := Levels.twice
  let p := fixed 2 3 4
  for v in [0,1,2,3,7,8,15,31,63,127,255,256,511,1024,32768,2^23,2^24-16,2^62-16] do
    let first := v-Levels.depth s v
    let prices := if v ≤ 256 then List.range (v+3) else
      ([0,first-1] ++ List.range' first (v-first+3))
    let mut yes := 0
    let mut checked := 0
    let mut seen := []
    for g in prices do
      let direct := solveLimit s v g
      unless direct.isNone == decide (g < first) do throw <| IO.userError "floor"
      if let some xs := direct then
        yes := yes+1
        let j := top xs.tail
        unless seen.contains j do seen := j::seen
      if v ≤ 32768 then
        match hit : Plan.build p v with
        | .error _ => throw <| IO.userError "budget"
        | .ok _ =>
          unless Plan.solve (impose p (profile hit) g) v == direct do
            throw <| IO.userError "threshold"
          checked := checked+1
    IO.println s!"{v},{prices.length},{yes},{prices.length-yes},{checked},{seen.length}"

end Experiments.NUPlanStudy
