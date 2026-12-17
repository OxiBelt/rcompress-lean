import RCompress.Algorithms.Reservation.PriceConstraints
import RCompress.Algorithms.Reservation.DemandRegret

namespace Experiments.NSPriceStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Regret

def run : IO Unit := do
  IO.println "v,h,p,r,plans,allocationChecks,allStops,lookupsSaved,maximum"
  for v in [0:13] do
    for (h,b,r) in [(1,2,v+1),(2,3,4),(3,4,4),(7,8,8)] do
      let p := fixed h b r
      match hit : Plan.build p v with
      | .error _ => throw <| IO.userError "source"
      | .ok s =>
        let c := profile hit
        let all := candidates p v
        let mut count := 0
        let mut checked := 0
        let mut high := 0
        for xs in all do
          let (total,price) := Regret.evaluate c xs
          let mut actual := 0
          for n in [1:v+1] do
            actual := max actual ((atDemand n xs).writes - (Plan.row s.rows n).spent)
            checked := checked+1
          unless total == xs.sum && price == actual do throw <| IO.userError "actual"
          count := count+xs.length
          high := max high price
        IO.println s!"{v},{h},{b},{r},{all.length},{count},{checked},{checked-count},{high}"

end Experiments.NSPriceStudy
