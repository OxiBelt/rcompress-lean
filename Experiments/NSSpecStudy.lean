import RCompress.Algorithms.Reservation.PriceConstraints
import RCompress.Algorithms.Reservation.RegretObjective

namespace Experiments.NSSpecStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Regret

def run : IO Unit := do
  IO.println "h,p,r,horizons,plans,referenceChecks,meanNumerator,maximumRegret,zeroRegret"
  for (h,b,r) in [(1,2,8),(2,3,3),(2,3,4),(3,4,4),(4,6,5),(7,8,9)] do
    let p := fixed h b r
    let mut paths := 0
    let mut terms := 0
    let mut total := 0
    let mut biggest := 0
    let mut equal := 0
    for v in [0:9] do
      let others := (Array.range (v+1)).map (candidates p)
      for xs in candidates p v do
        let g := loss p v xs
        let mut observed := 0
        for n in [1:v+1] do
          for ys in others[n]! do
            observed := max observed ((atDemand n xs).writes-ys.sum)
            terms := terms+1
        unless observed == g do throw <| IO.userError "regret"
        paths := paths+1
        total := total+g
        biggest := max biggest g
        if g == 0 then equal := equal+1
    IO.println s!"{h},{b},{r},9,{paths},{terms},{total},{biggest},{equal}"

end Experiments.NSSpecStudy
