import RCompress.Algorithms.Reservation.RetrievePolicy

namespace Experiments.NUReadStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Regret
open RCompress.LZ.Reservation.Regret.Levels
open RCompress.LZ.Reservation.Regret.Levels.Trade

def run : IO Unit := do
  IO.println "depth,limit,descriptors,totalExpanded,selectedMiddle,selectedPrice,allChecked"
  let s := Levels.twice
  for k in [0,1,2,3,4,7,8,15,16,23,24,32,62,64,127] do
    for v in [2^k-1,2^k,2^(k+1)-2] do
      let rows := Trade.points s v
      let plans := Trade.frontier s v
      let rebuilt := rows.map (retrieve s v)
      let some q := rows[rows.length/2]? | throw <| IO.userError "empty"
      let xs := retrieve s v q
      unless rebuilt == plans && xs.sum == q.writes &&
          (rows.map Point.writes).eraseDups.length == rows.length do
        throw <| IO.userError "recover"
      IO.println s!"{k},{v},{rows.length},{(plans.map List.length).sum},{xs.length},{xs.sum},{rebuilt.length}"

end Experiments.NUReadStudy
