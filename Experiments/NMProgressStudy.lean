import RCompress.Algorithms.Reservation.LimitedPotential

namespace Experiments.NMProgressStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Joint

def run : IO Unit := do
  IO.println "unit,effective,traffic,anchor,attempts,legal,minimumScaledIncrease"
  for d in [2,3,4,5,8,16,32] do
    if pos : 0 < d then
      for a in [d:2*d] do
        let r := if a == d then 8*d else (a*a-1)/(a-d)
        let start := 12*r*d
        let p := ratio a (a+d) r d pos
        let mut tested := 0
        let mut count := 0
        let mut least := 10^20
        for x in [start,start+1,2*start,100*start] do
          let high := a*(x+1)/d
          for y in [x+1,(x+high)/2,high] do
            let maxPaid := r*(x+1)/d-y
            for s in [x,2*x,maxPaid-1,maxPaid,maxPaid+1] do
              tested := tested+1
              if Can p x s y then
                let inc := 6*d*d*((s+y)*x-s*y)
                unless x*y ≤ inc do throw <| IO.userError "growth lower bound"
                least := min least (inc/(x*y))
                count := count+1
        IO.println s!"{d},{a},{r},{start},{tested},{count},{least}"

end Experiments.NMProgressStudy
