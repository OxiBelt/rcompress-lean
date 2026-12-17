import RCompress.Algorithms.Reservation.WorstProbeCost

namespace Experiments.NNSharpStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Plan

def run : IO Unit := do
  IO.println "v,successProbes,failureProbes,successWrites,successSlots,failedAt"
  for r in [1,2,4,8,16,32,64,256,512,1024,16384,65536] do
    let v := 2*r
    let .ok s := Plan.build (fixed 1 2 (v+1)) v | throw <| IO.userError "forced"
    let .error e := Plan.build (fixed 1 2 r) v | throw <| IO.userError "miss"
    let bill := (row s.rows v).spent
    unless 2*bill == v*(v+1) && s.probes == 2*v-1 && e.atSize == v && e.probes == s.probes do
      throw <| IO.userError "sharp"
    IO.println s!"{v},{s.probes},{e.probes},{bill},{s.rows.size},{e.atSize}"

end Experiments.NNSharpStudy
