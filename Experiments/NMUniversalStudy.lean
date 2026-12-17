import RCompress.Algorithms.Reservation.UniformFrontier

namespace Experiments.NMUniversalStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Joint

def run : IO Unit := do
  IO.println "unit,profiles,feasibleAtFour,refusedAtFour,checkedConstructed,smallerAccepted"
  for d in [1,2,3,4,5,8,16,32] do
    if pos : 0 < d then
      let mut total := 0
      let mut yes := 0
      let mut built := 0
      let mut low := 0
      for h in [0:3*d+1] do
        for p in [0:4*d+1] do
          let feasible := decide (Joint.Feasible h p (4*d) d)
          unless feasible == decide (2*d ≤ h ∧ 3*d ≤ p) do throw <| IO.userError "memory"
          total := total+1
          if feasible then
            yes := yes+1
            let plan := Joint.schedule h p d 4096
            unless accepts (ratio h p (4*d) d pos) plan do throw <| IO.userError "schedule"
            built := built+1
          if decide (Joint.Feasible h p (4*d-1) d) then low := low+1
      IO.println s!"{d},{total},{yes},{total-yes},{built},{low}"

end Experiments.NMUniversalStudy
