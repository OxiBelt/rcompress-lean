import RCompress.Algorithms.Reservation.RecordIncrement

namespace Experiments.NTSlopeStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Regret
open RCompress.LZ.Reservation.Regret.Levels

def run : IO Unit := do
  IO.println "family,increase,k,endpoint,oldPrice,newPrice,gap,earlierChecked"
  for (label,a,s) in [("double",2,Levels.twice),("unit",1,constantIncrease 0),
      ("add",5,constantIncrease 4),("add",79,constantIncrease 78)] do
    for k in [0,1,2,3,7,8,15,31,32,63,64,127] do
      let v := edge s k
      let x := Levels.fee s v
      let y := Levels.fee s (v+1)
      unless y == x+k+1 && Levels.depth s (v+1) == k+1 do throw <| IO.userError "record"
      let mut checked := 0
      for m in [0:min v 512] do
        unless Levels.fee s (m+1) ≤ Levels.fee s m+k do throw <| IO.userError "before"
        checked := checked+1
      IO.println s!"{label},{a},{k},{v},{x},{y},{y-x},{checked}"

end Experiments.NTSlopeStudy
