import RCompress.Algorithms.Reservation.JointRatios

namespace Experiments.NMPriceStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Joint

def run : IO Unit := do
  IO.println "denominator,hold,peak,effective,gridUpper,firstAllowed"
  for d in [1,2,3,4,5,8,16] do
    for h in ([d,d+1,d+d/2,2*d-1,2*d,3*d] : List Nat).eraseDups do
      for p in ([2*d,2*d+1,2*d+d/2,3*d-1,3*d,4*d] : List Nat).eraseDups do
        let a := speed h p d
        let cap := 4*d*d+4
        let pass := (List.range (cap+1)).find? (fun r => decide (Joint.Feasible h p r d))
        unless pass.isSome == decide (d < a) do throw <| IO.userError "ratio availability"
        if let some r := pass then
          unless r ≥ 4*d && a*a ≤ r*(a-d) do throw <| IO.userError "price lower bound"
        let result := (pass.map toString).getD "none"
        IO.println s!"{d},{h},{p},{a},{cap},{result}"

end Experiments.NMPriceStudy
