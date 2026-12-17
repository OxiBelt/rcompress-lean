import RCompress.Algorithms.Reservation.DemandRegret
import RCompress.Algorithms.Reservation.PriceConstraints
import RCompress.Algorithms.Reservation.RegretFrontier

namespace Experiments.NUMatchStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Regret
open RCompress.LZ.Reservation.Regret.Levels
open RCompress.LZ.Reservation.Regret.Levels.Trade

def run : IO Unit := do
  IO.println "v,position,parent,writes,excess,events,checkedTable"
  let s := Levels.twice
  let p := fixed 2 3 4
  for v in [0,1,3,7,15,31,32,127,255,256,1024,4096,32768,131072,2^23,2^24-16,2^62-16] do
    let all := Trade.points s v
    let profiles := Trade.frontier s v
    unless all.length == profiles.length do throw <| IO.userError "table"
    for (q,i) in all.zipIdx do
      let some xs := profiles[i]? | throw <| IO.userError "path"
      let small := decide (v ≤ 4096)
      unless q.parent == top xs.tail && q.writes == xs.sum && accepts p xs do
        throw <| IO.userError "descriptor"
      if small then
        match hit : Plan.build p v with
        | .error _ => throw <| IO.userError "feasible"
        | .ok _ =>
          unless evaluate (profile hit) xs == (q.writes,q.excess) do
            throw <| IO.userError "point"
      IO.println s!"{v},{i},{q.parent},{q.writes},{q.excess},{xs.length},{small}"

end Experiments.NUMatchStudy
