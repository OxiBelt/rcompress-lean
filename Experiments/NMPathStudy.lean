import RCompress.Algorithms.Reservation.UniformSchedule

namespace Experiments.NMPathStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Joint

def run : IO Unit := do
  IO.println "denominator,held,peak,writes,effective,ceiling,events,total"
  for d in [1,2,3,4,5,8,16,32] do
    if pos : 0 < d then
      for a in ([d+1,d+d/2+1,2*d-1,2*d] : List Nat).eraseDups do
        if d < a then
          let r := (a*a+(a-d)-1)/(a-d)
          for (h,peak) in [(a,3*d),(2*d,a+d),(a,a+d)] do
            let p := ratio h peak r d pos
            for v in [0,1,2,3,8,64,256,32768,8388608,2^24-16] do
              let plan := Joint.schedule h peak d v
              unless top plan == v && accepts p plan && plan.length ≤ v do
                throw <| IO.userError "sufficient construction"
              IO.println s!"{d},{h},{peak},{r},{a},{v},{plan.length},{plan.sum}"

end Experiments.NMPathStudy
