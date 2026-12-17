import RCompress.Algorithms.Reservation.PriceConstraints
import RCompress.Algorithms.Reservation.GuardedChoice

namespace Experiments.NQFallbackStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Plan RCompress.LZ.Reservation.Marks
open RCompress.LZ.Reservation.Marks.Capped

def run : IO Unit := do
  IO.println "v,h,p,r,requests,conservative,newlyAllowed,retried,earlyProbes,denseRetryProbes,largestCombined"
  for v in [0,1,2,7,31,64,127,511,4096] do
    for (h,b,r) in [(1,2,v+1),(2,3,3),(2,3,4),(3,4,4),(8,9,7)] do
      let p := fixed h b r
      let base := Plan.solve p v
      let cost := match Plan.build p v with
        | .ok s => s.probes
        | .error f => f.probes
      let mut prior := 0
      let mut new := 0
      let mut count := 0
      let mut probes := 0
      let mut peak := 0
      for w in [0,1,8,64,128,1024] do
        for b in [0,1,2,127,1024,65536] do
          let q := Resources.mk w b
          unless retry p q v == base do throw <| IO.userError "retry"
          let old := useMarks p v w b
          match decidePlan p q v with
          | .ok _ =>
            if old then prior := prior+1 else new := new+1
          | .error e =>
            unless !old && e.probes+cost ≤ 4*v do throw <| IO.userError "prior"
            count := count+1
            probes := probes+e.probes
            peak := max peak (e.probes+cost)
      IO.println s!"{v},{h},{b},{r},36,{prior},{new},{count},{probes},{count*cost},{peak}"

end Experiments.NQFallbackStudy
