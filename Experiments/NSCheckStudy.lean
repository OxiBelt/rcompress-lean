import RCompress.Algorithms.Reservation.PriceConstraints
import RCompress.Algorithms.Reservation.RegretDecision

namespace Experiments.NSCheckStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Regret

def run : IO Unit := do
  IO.println "v,h,p,r,trials,budgetRejected,smallest,probes,chargedAllRows"
  for v in [0,1,2,3,7,15,31,64,127,257,511] do
    for (h,b,r) in [(1,2,v+1),(2,3,4),(3,4,4),(7,8,7)] do
      let p := fixed h b r
      match out : Plan.build p v with
      | .error _ => throw <| IO.userError "source"
      | .ok _ =>
        let c := profile out
        let upper := c.amount v
        let mut last := false
        let mut trials := 0
        let mut refused := 0
        let mut probes := 0
        let mut first := none
        let maxG := if h == 1 then 1 else upper
        for g in [0:maxG+1] do
          let (ok,cost) := query p c v g
          unless (!last || ok) && cost ≤ 2*v-1 do throw <| IO.userError "comparison"
          if !ok then refused := refused+1
          if ok && !last then first := some g
          last := ok
          trials := trials+1
          probes := probes+cost
        let some n := first | throw <| IO.userError "empty set"
        IO.println s!"{v},{h},{b},{r},{trials},{refused},{n},{probes},{trials*(2*v-1)}"

end Experiments.NSCheckStudy
