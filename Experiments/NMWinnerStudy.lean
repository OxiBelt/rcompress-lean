import RCompress.Algorithms.Reservation.TrafficThreshold

namespace Experiments.NMWinnerStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Joint

def run : IO Unit := do
  IO.println "denominator,policies,feasible,unbounded,minimumNumerator,maximumNumerator"
  for d in [1,2,3,4,6,8,16,32,64] do
    let mut total := 0
    let mut yes := 0
    let mut low := 4*d*d+1
    let mut high := 0
    for h in [0:2*d+2] do
      for p in [0:3*d+2] do
        total := total+1
        match Joint.threshold h p d with
        | none =>
          unless h ≤ d || p ≤ 2*d do throw <| IO.userError "feasible rates missed"
        | some r =>
          unless decide (Joint.Feasible h p r d) && !decide (Joint.Feasible h p (r-1) d) do
            throw <| IO.userError "not minimal"
          yes := yes+1
          low := min low r
          high := max high r
    IO.println s!"{d},{total},{yes},{total-yes},{low},{high}"

end Experiments.NMWinnerStudy
