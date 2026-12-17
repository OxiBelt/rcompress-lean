import RCompress.Algorithms.Reservation.ExtensionLimit

namespace Experiments.NLReachStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation

def run : IO Unit := do
  IO.println "held,peak,traffic,previous,priorWork,largest,offers,blocked"
  for (h,m,t) in [(1,2,4),(2,2,4),(2,3,3),(2,3,4),(3,4,4),(4,5,7)] do
    let b := fixed h m t
    for x in [0,1,2,3,4,7,16,32,127] do
      for paid in ([0,x,x+1,2*x,3*x,4*x,7*x+31] : List Nat).eraseDups do
        let endpoint := Reservation.reach b x paid
        let prices := (List.range (h*(x+1)+3)).filter (fun y => decide (Can b x paid y))
        unless prices == List.range' (x+1) (endpoint-x) do throw <| IO.userError "feasibility"
        let largest := if endpoint ≤ x then "none" else toString endpoint
        IO.println s!"{h},{m},{t},{x},{paid},{largest},{prices.length},{decide (endpoint ≤ x)}"

end Experiments.NLReachStudy
