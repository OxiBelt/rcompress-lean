import RCompress.Algorithms.Reservation.ScaledGap

namespace Experiments.NMGapStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Joint

def run : IO Unit := do
  IO.println "unit,speed,writeRate,anchor,points,minimumResidual"
  for d in [2,3,4,5,8,16,32] do
    for a in [d:2*d] do
      let r := if d == a then 8*d else (a*a-1)/(a-d)
      let start := 12*r*d
      let mut m := start^4
      let mut points := 0
      for x in [start,start+1,2*start,10*start+1] do
        for t in [d*x,a*x-1,a*x,a*x+1,a*x+2*d,a*x+3*d] do
          let lhs := r*x*t + x*x
          let rhs := t*t + r*d*x*x + 3*r*d*x
          unless 2*a ≤ r && r*a < a*a+r*d && lhs ≤ rhs do throw <| IO.userError "quadratic"
          m := min m (rhs-lhs)
          points := points+1
      IO.println s!"{d},{a},{r},{start},{points},{m}"

end Experiments.NMGapStudy
