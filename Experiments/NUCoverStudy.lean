import RCompress.Algorithms.Reservation.PriceConstraints
import RCompress.Algorithms.Reservation.DominatingPolicy

namespace Experiments.NUCoverStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Regret
open RCompress.LZ.Reservation.Regret.Levels
open RCompress.LZ.Reservation.Regret.Levels.Trade

def run : IO Unit := do
  IO.println "v,plans,points,members,strictlyDominated,minimumCandidates,maximumCandidates"
  let s := Levels.twice
  let p := fixed 2 3 4
  for v in [0:15] do
    let prices := (Array.range (v+1)).map (Regret.baseline p)
    let rows := Trade.points s v
    let paths := candidates p v
    let mut same := 0
    let mut low := rows.length
    let mut high := 0
    for xs in paths do
      let g := worst (fun n => (atDemand n xs).writes-prices[n]!) (List.range' 1 v)
      let subs := (eligible s v xs.sum).filter (fun q => q.excess ≤ g)
      unless !subs.isEmpty do throw <| IO.userError "coverage"
      if subs.any (fun q => q.writes == xs.sum && q.excess == g) then same := same+1
      low := min low subs.length
      high := max high subs.length
    IO.println s!"{v},{paths.length},{rows.length},{same},{paths.length-same},{low},{high}"

end Experiments.NUCoverStudy
