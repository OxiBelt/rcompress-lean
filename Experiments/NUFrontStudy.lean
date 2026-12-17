import RCompress.Algorithms.Reservation.PriceConstraints
import RCompress.Algorithms.Reservation.PolicyFrontier

namespace Experiments.NUFrontStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Regret
open RCompress.LZ.Reservation.Regret.Levels
open RCompress.LZ.Reservation.Regret.Levels.Trade

def run : IO Unit := do
  IO.println "v,feasible,depth,evaluatedPairs,efficient,covered,efficientTies"
  let p := fixed 2 3 4
  let s := Levels.twice
  for v in [1:14] do
    let prices := (Array.range (v+1)).map (baseline p)
    let all := (candidates p v).map fun xs =>
      (xs,worst (fun n => (atDemand n xs).writes-prices[n]!) (List.range' 1 v))
    let choices := (List.range (Levels.depth s v)).map (candidate s v)
    let mut good := 0
    let mut compared := 0
    let mut ties := 0
    for (xs,g) in all do
      let mut ok := true
      let mut tied := 0
      for (ys,k) in all do
        compared := compared+1
        if k ≤ g && ys.sum ≤ xs.sum then
          if k < g || ys.sum < xs.sum then ok := false
          else if xs != ys then tied := tied+1
      unless ok == choices.contains xs do throw <| IO.userError "front"
      if ok then
        good := good+1
        ties := ties+tied
    unless choices.all (fun xs => accepts p xs && top xs == v) do throw <| IO.userError "escape"
    IO.println s!"{v},{all.length},{choices.length},{compared},{good},{choices.eraseDups.length},{ties}"

end Experiments.NUFrontStudy
