import RCompress.Algorithms.Reservation.ProfileSize

namespace Experiments.NUSizeStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Regret
open RCompress.LZ.Reservation.Regret.Levels
open RCompress.LZ.Reservation.Regret.Levels.Trade

def run : IO Unit := do
  IO.println "ceiling,depth,distinct,minimumLoss,maximumLoss,leastPrice,greatestPrice,totalOutput"
  let s := Levels.twice
  for k in [0,1,2,3,4,7,12,15,16,23,24,31,32,62,63,64,127] do
    for v in [2^k-1,2^k,2^k+1,2^k+2^(k/2)-1,2^(k+1)-2] do
      let xs := Trade.frontier s v
      let depth := Levels.depth s v
      let mut price := 0
      let mut regret := v+1
      let mut written := 0
      let mut worst := 0
      for path in xs do
        let score := if v == 0 then 0 else v-gain s (top path.tail)
        unless (v == 0 || price < path.sum) && score < regret && path.length == depth do
          throw <| IO.userError "order"
        price := path.sum
        regret := score
        worst := max worst score
        written := written+path.length
      unless xs.length ≤ max 1 depth && xs.length == xs.eraseDups.length && regret == v-depth do
        throw <| IO.userError "bounds"
      IO.println s!"{v},{depth},{xs.length},{regret},{worst},{(xs.headD []).sum},{price},{written}"

end Experiments.NUSizeStudy
