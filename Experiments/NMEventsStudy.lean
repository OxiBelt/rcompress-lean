import RCompress.Algorithms.Reservation.ResizeLimit

namespace Experiments.NMEventsStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Joint

def run : IO Unit := do
  IO.println "numerator,denominator,ceiling,events,upperBound,maxStepsPerDouble"
  for d in [1,2,3,4,7,16,31,64] do
    for a in ([d+1,d+d/4+1,d+d/2+1,2*d] : List Nat).eraseDups do
      for v in [0,1,2,3,15,16,255,256,32768,8388608,2^24-16,2^32-1,2^62-16] do
        let path := Joint.schedule a (a+d) d v
        let n := min v (depth a d v)
        unless path.length ≤ n && top path == v do throw <| IO.userError "event bound"
        IO.println s!"{a},{d},{v},{path.length},{n},{interval a d}"

end Experiments.NMEventsStudy
