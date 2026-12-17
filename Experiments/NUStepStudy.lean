import RCompress.Algorithms.Reservation.RepeatedGain

namespace Experiments.NUStepStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Regret
open RCompress.LZ.Reservation.Regret.Levels
open RCompress.LZ.Reservation.Regret.Levels.Trade

def run : IO Unit := do
  IO.println "family,stride,queries,offImage,onImage,recursiveJumps,maximum"
  for (label,k,s) in [("binary",2,Levels.twice),("linear",1,constantIncrease 0),
      ("linear",3,constantIncrease 2),("linear",16,constantIncrease 15)] do
    let mut seen := 0
    let mut deep := 0
    let mut maximum := 0
    for x in [0:1024] do
      let j := s.parent x
      let inside := x == s.high j
      let g := gain s x
      unless g == (if inside then gain s j+1 else 1) do throw <| IO.userError "jump"
      if inside then seen := seen+1
      if 2 < g then deep := deep+1
      maximum := max maximum g
    IO.println s!"{label},{k},1024,{1024-seen},{seen},{deep},{maximum}"

end Experiments.NUStepStudy
