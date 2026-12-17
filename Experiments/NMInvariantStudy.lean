import RCompress.Algorithms.Reservation.ScaledPotential

namespace Experiments.NMInvariantStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Joint

def run : IO Unit := do
  IO.println "rate,denominator,work,oldCapacity,priorCost,next,slack"
  for d in [1,2,3,4,5,8,16] do
    if pos : 0 < d then
      for a in [d+1:2*d+1] do
        let r := (a*a+(a-d)-1)/(a-d)
        let p := ratio a (a+d) r d pos
        for x in [0,1,2,3,5,7,16,31,64,127,256,65535] do
          let paid := a*x/(a-d)
          let y := target a d x
          unless decide (Can p x paid y) && (paid+y)*(a-d) ≤ a*y do
            throw <| IO.userError "reservation credit"
          IO.println s!"{a},{d},{r},{x},{paid},{y},{r*(x+1)-(paid+y)*d}"

end Experiments.NMInvariantStudy
