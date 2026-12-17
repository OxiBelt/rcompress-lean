import RCompress.Algorithms.Reservation.PriceConstraints
import RCompress.Algorithms.Reservation.RegretSearch

namespace Experiments.NSFeasibleStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Regret

def run : IO Unit := do
  IO.println "v,h,p,r,minimum,calls,probes,logBound,linearQueries,oracleCheck"
  for v in [0,1,2,3,4,5,6,7,8,15,31,32,63,127,256,511,1024,4096,32768] do
    for (h,b,r) in [(1,2,v+1),(2,3,4),(3,4,4),(8,10,10)] do
      let p := fixed h b r
      match hit : Plan.build p v with
      | .error _ => throw <| IO.userError "baseline"
      | .ok _ =>
        let c := profile hit
        let q := locate p c v
        unless possible p c v q.gap && (q.gap == 0 || !possible p c v (q.gap-1)) &&
            q.calls ≤ height v && q.probes ≤ q.calls*(2*v-1) do throw <| IO.userError "bound"
        let checked := decide (v ≤ 8)
        if checked then
          unless q.gap == least p v do throw <| IO.userError "exhaustive"
        IO.println s!"{v},{h},{b},{r},{q.gap},{q.calls},{q.probes},{height v},{q.gap+1},{checked}"

end Experiments.NSFeasibleStudy
