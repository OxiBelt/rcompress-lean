import RCompress.Algorithms.Reservation.PrefixControl

namespace Experiments.NUCostStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Regret
open RCompress.LZ.Reservation.Regret.Levels
open RCompress.LZ.Reservation.Regret.Levels.Trade

def run : IO Unit := do
  IO.println "family,increase,targets,stops,attained,slackTotal,worstSlack"
  for (label,m,s) in [("double",2,Levels.twice),("fixed",1,constantIncrease 0),
      ("fixed",3,constantIncrease 2),("fixed",31,constantIncrease 30)] do
    let mut count := 0
    let mut tight := 0
    let mut sum := 0
    let mut largest := 0
    let prices := (Array.range 258).map (Levels.fee s)
    for v in [0:257] do
      let xs := Levels.chain s v
      let g := v+1-gain s v
      let mut high := 0
      for n in [1:v+1] do
        let loss := (atDemand n xs).writes-prices[n]!
        unless loss ≤ g do throw <| IO.userError "prefix"
        count := count+1
        high := max high loss
      if high == g then tight := tight+1
      sum := sum+g-high
      largest := max largest (g-high)
    IO.println s!"{label},{m},257,{count},{tight},{sum},{largest}"

end Experiments.NUCostStudy
