import RCompress.Algorithms.Reservation.PriceConstraints
import RCompress.Algorithms.Reservation.RegretOracle

namespace Experiments.NSOracleStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Regret

def run : IO Unit := do
  IO.println "h,p,r,v,feasible,possible,minimax,tied,bill,events,highestTiePrice"
  for (h,b,r) in [(0,1,1),(1,2,3),(1,2,12),(2,3,4),(3,4,4),(7,8,9)] do
    let p := fixed h b r
    for v in [0:9] do
      let all := candidates p v
      match exhaustive p v with
      | none =>
        unless all.isEmpty do throw <| IO.userError "miss"
        IO.println s!"{h},{b},{r},{v},false,0,0,0,0,0,0"
      | some xs =>
        let g := loss p v xs
        let mut ties := 0
        let mut high := 0
        for ys in all do
          let other := loss p v ys
          if g == other then
            ties := ties+1
            high := max high ys.sum
          unless g < other || (g == other && xs.sum ≤ ys.sum) do
            throw <| IO.userError "competitor"
        IO.println s!"{h},{b},{r},{v},true,{all.length},{g},{ties},{xs.sum},{xs.length},{high}"

end Experiments.NSOracleStudy
