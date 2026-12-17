import RCompress.Algorithms.Reservation.PriceConstraints
import RCompress.Algorithms.Reservation.ThresholdParent

namespace Experiments.NUParentStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Regret
open RCompress.LZ.Reservation.Regret.Levels
open RCompress.LZ.Reservation.Regret.Levels.Trade

def run : IO Unit := do
  IO.println "ceiling,depth,candidates,minimumParent,maximumParent,distinctParents,firstPrice,lastPrice"
  let p := fixed 2 3 4
  let s := Levels.twice
  for v in [1,2,3,4,5,7,8,15,16,31,32,63,254,255,256,511,32768,2^23,2^24-16,2^62-16] do
    let depth := Levels.depth s v
    let mut seen := []
    for k in [0:depth] do
      let xs := candidate s v k
      let j := Trade.pivot s v k
      unless s.parent v ≤ j && j < v && xs.length == depth && accepts p xs &&
          top xs.tail == j do throw <| IO.userError "pivot"
      unless seen.contains j do seen := j::seen
    let last := Trade.pivot s v (depth-1)
    unless last == edge s (depth-1) do throw <| IO.userError "terminal"
    IO.println s!"{v},{depth},{depth},{s.parent v},{last},{seen.length},{(candidate s v 0).sum},{(candidate s v (depth-1)).sum}"

end Experiments.NUParentStudy
