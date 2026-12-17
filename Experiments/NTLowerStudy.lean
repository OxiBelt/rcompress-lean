import RCompress.Algorithms.Reservation.PriceConstraints
import RCompress.Algorithms.Reservation.RegretLower

namespace Experiments.NTLowerStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Regret
open RCompress.LZ.Reservation.Regret.Levels

def run : IO Unit := do
  IO.println "v,plans,minimumBound,checkedComparisons,lowerTies,finalBoundTies"
  let p := fixed 2 3 4
  for v in [1:15] do
    let s := Levels.twice
    let all := candidates p v
    let minG := v-Levels.depth s v
    let mut count := 0
    let mut ties := 0
    let mut atLast := 0
    for xs in all do
      let j := top xs.tail
      let onset := (atDemand (j+1) xs).writes-Levels.fee s (j+1)
      let mut worst := 0
      for n in [1:v+1] do
        worst := max worst ((atDemand n xs).writes-Levels.fee s n)
        count := count+1
      unless minG ≤ onset && onset ≤ worst && v ≤ onset+Levels.depth s (j+1) do
        throw <| IO.userError "last"
      if worst == minG then ties := ties+1
      if onset == minG then atLast := atLast+1
    IO.println s!"{v},{all.length},{minG},{count},{ties},{atLast}"

end Experiments.NTLowerStudy
