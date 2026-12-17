import RCompress.Algorithms.Reservation.UnitPredecessors

namespace Experiments.NTUnitStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Regret
open RCompress.LZ.Reservation.Regret.Levels

def run : IO Unit := do
  IO.println "family,parameter,queries,stays,jumps,records"
  for (label,m,s) in [("double",2,Levels.twice),("linear",1,constantIncrease 0),
      ("linear",2,constantIncrease 1),("linear",17,constantIncrease 16),
      ("linear",511,constantIncrease 510)] do
    let mut jump := 0
    let mut records := 0
    for v in [0:65536] do
      let x := s.parent v
      let y := s.parent (v+1)
      unless x ≤ y && y ≤ x+1 && y < v+1 && s.parent (s.high v) == v &&
          s.parent (s.high v+1) == v+1 do throw <| IO.userError "jump"
      if x < y then jump := jump+1
      if s.high x == v then records := records+1
    IO.println s!"{label},{m},65536,{65536-jump},{jump},{records}"

end Experiments.NTUnitStudy
