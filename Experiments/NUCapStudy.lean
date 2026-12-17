import RCompress.Algorithms.Reservation.PriceConstraints
import RCompress.Algorithms.Reservation.BudgetWitness

namespace Experiments.NUCapStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Regret
open RCompress.LZ.Reservation.Regret.Levels
open RCompress.LZ.Reservation.Regret.Levels.Trade

def run : IO Unit := do
  IO.println "v,depth,minimum,targets,feasible,accepted,alternatives,competingChecks"
  let p := fixed 2 3 4
  let s := Levels.twice
  for v in [1:13] do
    let prices := (Array.range (v+1)).map (Levels.fee s)
    let others := (candidates p v).map fun xs =>
      (xs,worst (fun n => (atDemand n xs).writes-prices[n]!) (List.range' 1 v))
    let mut yes := 0
    let mut fit := 0
    let mut tests := 0
    let mut can := 0
    for g in [0:v+3] do
      let k := Trade.target v g
      let xs := candidate s v k
      let mut present := false
      for (ys,w) in others do
        if w ≤ g then
          tests := tests+1
          unless xs.sum ≤ ys.sum && Trade.pivot s v k ≤ top ys.tail do
            throw <| IO.userError "cheaper"
          present := true
      let eligible := decide (k < Levels.depth s v)
      unless eligible == present do throw <| IO.userError "fit"
      if present then
        can := can+1
        if accepts p xs then yes := yes+1
        if xs.sum-prices[top xs.tail+1]! ≤ g then fit := fit+1
      unless yes == can && fit == can do throw <| IO.userError "bad"
    IO.println s!"{v},{Levels.depth s v},{v-Levels.depth s v},{v+3},{can},{fit},{others.length},{tests}"

end Experiments.NUCapStudy
