import RCompress.Algorithms.Reservation.PivotChanges

namespace Experiments.NVChangeStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Regret
open RCompress.LZ.Reservation.Regret.Levels
open RCompress.LZ.Reservation.Regret.Levels.Trade
open RCompress.LZ.Reservation.Regret.Levels.Trade.Bits

def run : IO Unit := do
  IO.println "depth,queries,kept,skipped,lastKept,allSet,allClear"
  for k in [1,2,3,4,5,6,7,8,9,10,11,12,16,23,24,62,64,127] do
    let start := 2^k-1
    let cap := 2^(k+1)-2
    let mut n := 0
    let mut yes := 0
    let mut last := 0
    let mut clear := 0
    let mut set := 0
    for v in (List.range' start (min 512 (2^k))) ++ [cap,cap-1] do
      let choices := Trade.cuts Levels.twice v
      for i in [0:k] do
        unless Bits.keep v i == choices.contains i do throw <| IO.userError "selection"
        if Bits.keep v i then yes := yes+1
        n := n+1
      if choices.contains (k-1) then last := last+1
      if choices.length == 1 then set := set+1
      if choices.length == k then clear := clear+1
    IO.println s!"{k},{n},{yes},{n-yes},{last},{set},{clear}"

end Experiments.NVChangeStudy
