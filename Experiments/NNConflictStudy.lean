import RCompress.Algorithms.Reservation.PriceConstraints
import RCompress.Algorithms.Reservation.HorizonConflict

namespace Experiments.NNConflictStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Plan

def run : IO Unit := do
  IO.println "horizon,valid,simultaneous,leastWorst,leastTotal,terminalBestWorst"
  let p := fixed 2 3 4
  for v in [0:15] do
    let .ok s := Plan.build p v | throw <| IO.userError "bound"
    let terminal := (row s.rows v).spent
    let mut successful := 0
    let mut largest := none
    let mut total := none
    let mut terminalWorst := 0
    let all := candidates p v
    for xs in all do
      let mut high := 0
      let mut sum := 0
      for n in [1:v+1] do
        let low := (row s.rows n).spent
        let cost := (clip n xs).sum
        unless low ≤ cost do throw <| IO.userError "oracle lower bound"
        high := max high (cost-low)
        sum := sum+(cost-low)
      if high == 0 then successful := successful+1
      if xs.sum == terminal then terminalWorst := high
      largest := some (min high (largest.getD high))
      total := some (min sum (total.getD sum))
    unless decide (successful > 0) == decide (v ≤ 2) do throw <| IO.userError "first conflict"
    IO.println s!"{v},{all.length},{successful},{largest.getD 0},{total.getD 0},{terminalWorst}"

end Experiments.NNConflictStudy
