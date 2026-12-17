import RCompress.Algorithms.Reservation.FactorProof

namespace Experiments.NLFactorStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation

def run : IO Unit := do
  IO.println "multiplier,depth,capacity,liveRatio,peakRatio,workNumerator,workDenominator,total"
  for t in [1,2,3,4,7,15] do
    if pos : 0 < t then
      let p := factorBudget t pos
      for i in [0:16] do
        let plan := geometric t i
        unless accepts p plan && plan.sum*t+1 == (t+1)^(i+1) do throw <| IO.userError "factor"
        IO.println s!"{t+1},{i},{(t+1)^i},{t+1},{t+2},{(t+1)^2},{t},{plan.sum}"

end Experiments.NLFactorStudy
