import RCompress.Algorithms.Reservation.PriceConstraints
import RCompress.Algorithms.Reservation.RegretReduction

namespace Experiments.NSEquationStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Regret

def run : IO Unit := do
  IO.println "v,h,p,r,plans,thresholds,checks,positive,firstFeasible"
  for v in [0:9] do
    for (h,b,r) in [(1,2,v+1),(2,3,4),(3,4,4),(8,10,9)] do
      let p := fixed h b r
      match out : Plan.build p v with
      | .error _ => throw <| IO.userError "baseline"
      | .ok _ =>
        let c := profile out
        let all := candidates p v
        let mut count := 0
        let mut first := none
        for xs in all do
          let price := loss p v xs
          for g in [0:v+2] do
            let yes := accepts (impose p c g) xs
            unless yes == decide (price ≤ g) do throw <| IO.userError "reduction"
            if yes then
              first := some (min g (first.getD g))
              count := count+1
        IO.println s!"{v},{h},{b},{r},{all.length},{v+2},{all.length*(v+2)},{count},{first.getD (v+2)}"

end Experiments.NSEquationStudy
