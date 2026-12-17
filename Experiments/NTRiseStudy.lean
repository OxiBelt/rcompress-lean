import RCompress.Algorithms.Reservation.CostIncrements

namespace Experiments.NTRiseStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Regret
open RCompress.LZ.Reservation.Regret.Levels

def run : IO Unit := do
  IO.println "family,m,targets,largestJump,equalities,strictlyBelow,totalIncrease"
  for (k,m,s) in [("double",2,Levels.twice),("linear",1,constantIncrease 0),
      ("linear",3,constantIncrease 2),("linear",7,constantIncrease 6),
      ("linear",128,constantIncrease 127)] do
    let mut last := 0
    let mut high := 0
    let mut eq := 0
    for i in [1:1025] do
      let fee := Levels.fee s i
      let layers := Levels.depth s i
      unless last < fee && fee ≤ last+layers do throw <| IO.userError "jump"
      if fee == last+layers then eq := eq+1
      high := max high (fee-last)
      last := fee
    IO.println s!"{k},{m},1024,{high},{eq},{1024-eq},{last}"

end Experiments.NTRiseStudy
