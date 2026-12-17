import RCompress.Algorithms.Reservation.ExtensionLimit
import RCompress.Algorithms.Reservation.CapacityCertificate

namespace Experiments.NMIndexStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Joint

def run : IO Unit := do
  IO.println "unit,held,peak,traffic,steps,final,totalWrites,index,blockedAtEnd"
  for d in [1,2,3,4,7,16] do
    if pos : 0 < d then
      for a in [d:2*d] do
        let r := if d == a then 8*d else (a*a-1)/(a-d)
        for (h,b) in [(a,3*d),(2*d,d+a)] do
          let budget := ratio h b r d pos
          let mut x := 0
          let mut paid := 0
          let mut i := 0
          let mut steps := 0
          for _ in [0:256] do
            let y := Reservation.reach budget x paid
            if y ≤ x then break
            i := if 12*r*d ≤ x then i+1 else 0
            steps := steps+1
            x := y
            paid := paid+y
            unless i*x ≤ 6*d*d*paid && x+1 ≤ 48*r*d*4^i do
              throw <| IO.userError "certificate"
          let blocked := decide (Reservation.reach budget x paid ≤ x)
          IO.println s!"{d},{h},{b},{r},{steps},{x},{paid},{i},{blocked}"

end Experiments.NMIndexStudy
