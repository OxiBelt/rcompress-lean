import RCompress.Algorithms.Reservation.TrafficThreshold
import RCompress.Algorithms.Reservation.Undominated

namespace Experiments.NMOptimalStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Joint

def run : IO Unit := do
  IO.println "growth,baseUnit,held,transient,traffic,scaledUnit,tests,strictImprovements"
  for d in [1,2,3,4,5,7,8] do
    for a in [d+1:2*d+1] do
      let m := a-d
      let u := a*m
      let v := (a+d)*m
      let r := a*a
      let k := d*m
      let mut smaller := 0
      let mut checked := 0
      for x in [0:u+1] do
        for y in [0:v+1] do
          match Joint.threshold x y k with
          | none => pure ()
          | some z =>
            if z ≤ r && (x != u || y != v || z != r) then smaller := smaller+1
          checked := checked+1
      unless smaller == 0 && Joint.threshold u v k == some r do throw <| IO.userError "dominance"
      IO.println s!"{a},{d},{u},{v},{r},{k},{checked},{smaller}"

end Experiments.NMOptimalStudy
