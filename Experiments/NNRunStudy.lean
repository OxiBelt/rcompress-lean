import RCompress.Algorithms.Reservation.PriceConstraints
import RCompress.Algorithms.Reservation.GrowTable

namespace Experiments.NNRunStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Plan

def run : IO Unit := do
  IO.println "limit,h,p,r,splits,complete,blocked,index,probes"
  for v in [0,1,2,7,25,127,513] do
    for (h,a,r) in [(0,1,1),(1,3,5),(2,3,4),(2,3,3),(4,5,4)] do
      let p := fixed h a r
      let result := Plan.build p v
      let mut complete := 0
      for m in [0:v+1] do
        let joined := (Plan.build p m).bind (fun t => Plan.fill p t (v-m))
        match result,joined with
        | .ok a,.ok b =>
          unless a.rows == b.rows && a.cursor == b.cursor && a.probes == b.probes do
            throw <| IO.userError "completion"
          complete := complete+1
        | .error x,.error y => unless x == y do throw <| IO.userError "disagreement"
        | _,_ => throw <| IO.userError "status"
      let (index,cost) := match result with
        | .ok t => (t.cursor,t.probes)
        | .error e => (e.atSize,e.probes)
      IO.println s!"{v},{h},{a},{r},{v+1},{complete},{v+1-complete},{index},{cost}"

end Experiments.NNRunStudy
