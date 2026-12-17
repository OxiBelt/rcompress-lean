import RCompress.Algorithms.Reservation.ProfileWindows

namespace Experiments.NUCasesStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Regret
open RCompress.LZ.Reservation.Regret.Levels
open RCompress.LZ.Reservation.Regret.Levels.Trade

def run : IO Unit := do
  IO.println "family,v,points,budgets,accepted,refused,leastExtra,leastWrites"
  for (label,v) in [("empty",0),("tiny",3),("small",256),("deflate",32768),
      ("frame",131072),("http",2^23),("brotli",2^24-16),("large",2^62-16)] do
    let s := Levels.twice
    let rows := Trade.points s v
    let mut tests := 0
    let mut pass := 0
    for q in rows do
      for b in [q.writes-1,q.writes,q.writes+1] do
        let chosen := Trade.pick s v b
        for g in [q.excess-1,q.excess,q.excess+1] do
          let yes := Trade.fits s v b g
          let check := (solveLimit s v g).any (fun xs => xs.sum ≤ b)
          let other := chosen.any fun xs => v-gain s (top xs.tail) ≤ g
          unless yes == check && yes == other do throw <| IO.userError "duality"
          if yes then pass := pass+1
          tests := tests+1
    let some first := rows.head? | throw <| IO.userError "empty"
    let some last := rows.getLast? | throw <| IO.userError "empty"
    IO.println s!"{label},{v},{rows.length},{tests},{pass},{tests-pass},{last.excess},{first.writes}"

end Experiments.NUCasesStudy
