import RCompress.Algorithms.Reservation.ExactExcess

namespace Experiments.NUActualStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Regret
open RCompress.LZ.Reservation.Regret.Levels
open RCompress.LZ.Reservation.Regret.Levels.Trade

def run : IO Unit := do
  IO.println "profile,m,targets,candidates,allStops,terminalControls,worst"
  for (label,m,s) in [("double",2,Levels.twice),("fixed",1,constantIncrease 0),
      ("fixed",3,constantIncrease 2),("fixed",31,constantIncrease 30)] do
    let prices := (Array.range 130).map (Levels.fee s)
    let mut count := 0
    let mut stops := 0
    let mut high := 0
    let mut atEnd := 0
    for v in [1:129] do
      for j in [s.parent v:v] do
        let xs := v::Levels.chain s j
        let mut g := 0
        for n in [1:v+1] do
          let cost := (atDemand n xs).writes-prices[n]!
          g := max g cost
          stops := stops+1
        unless g+gain s j == v && g == xs.sum-prices[j+1]! do throw <| IO.userError "formula"
        if j+1 == v then atEnd := atEnd+1
        count := count+1
        high := max high g
    IO.println s!"{label},{m},128,{count},{stops},{atEnd},{high}"

end Experiments.NUActualStudy
