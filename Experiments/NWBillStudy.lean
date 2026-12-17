import RCompress.Algorithms.Reservation.CompleteOracle
import RCompress.Algorithms.Reservation.GrowthCheckpoint

namespace Experiments.NWBillStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Buffer

def run : IO Unit := do
  IO.println "ceiling,plans,splits,earlierQueries,terminalFull,transitionChecks"
  for w in [0:13] do
    let all := schedules w
    let mut splits := 0
    let mut tests := 0
    let mut finish := 0
    let mut steps := 0
    for xs in all do
      for i in [0:xs.length+1] do
        let ys := xs.drop i
        splits := splits+1
        let prev := top ys
        for n in [0:prev+1] do
          unless atDemand n xs == atDemand n ys do throw <| IO.userError "future"
          tests := tests+1
        if i == 0 then
          unless prev == w do throw <| IO.userError "terminal"
          finish := finish+1
        else
          let next := top (xs.drop (i-1))
          unless prev < next && next ≤ w && atDemand (prev+1) xs == current (next::ys) do
            throw <| IO.userError "next"
          steps := steps+1
    IO.println s!"{w},{all.length},{splits},{tests},{finish},{steps}"

end Experiments.NWBillStudy
