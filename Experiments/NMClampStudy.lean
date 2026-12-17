import RCompress.Algorithms.Reservation.GrowthConstraint

namespace Experiments.NMClampStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Joint

def run : IO Unit := do
  IO.println "d,live,peak,traffic,growth,gap,affordable"
  for d in [1,2,3,4,7,16] do
    if pos : 0 < d then
      for h in ([0,d,d+1,d+d/2,2*d-1,2*d] : List Nat).eraseDups do
        for p in ([0,d,2*d,2*d+1,2*d+d/2,3*d] : List Nat).eraseDups do
          for r in [4*d,4*d+1,5*d,6*d,8*d] do
            if !decide (Joint.Feasible h p r d) then
              let a := speed h p d
              let scale := ratio h p r d pos
              let mut feasible := 0
              for x in [0,1,2,3,4,7,15,32,64] do
                for y in [x+1:2*x+5] do
                  if Can scale x x y then
                    unless y*d ≤ a*x+3*d do throw <| IO.userError "ceiling"
                    feasible := feasible+1
              unless 2*a ≤ r && r*a < a*a+r*d do throw <| IO.userError "gap"
              IO.println s!"{d},{h},{p},{r},{a},{a*a+r*d-r*a},{feasible}"

end Experiments.NMClampStudy
