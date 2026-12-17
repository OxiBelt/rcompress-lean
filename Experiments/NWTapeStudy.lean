import RCompress.Algorithms.Reservation.UniformSchedule
import RCompress.Algorithms.Reservation.ReserveStage

namespace Experiments.NWTapeStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Buffer

def run : IO Unit := do
  IO.println "w,states,distances,valid,localReads,ringReads,unavailable,blockedByWindow"
  for w in [0,1,2,3,4,7,8,15,31,63,64,127,257] do
    let mut states := 0
    let mut tests := 0
    let mut nearby := 0
    let mut old := 0
    let mut window := 0
    for prior in [0,1,2,w/2,w-1,w,w+1,w+9] do
      let init := (List.range prior).map fun i => UInt8.ofNat (i*127+3)
      let a := Buffer.start (Joint.schedule 2 3 1 w) init
      for fresh in [0,1,2,w/2,w,w+1,2*w+3] do
        let block := (List.range fresh).map fun i => UInt8.ofNat (i*13+149)
        let t := (Buffer.stage a).append block
        let all := init++block
        states := states+1
        for d in [1:all.length+2] do
          let eligible := decide (d ≤ w ∧ d ≤ t.available)
          unless eligible == decide (d ≤ w ∧ d ≤ all.length) do throw <| IO.userError "admission"
          tests := tests+1
          if eligible then
            unless some (t.back d) == all[all.length-d]? do throw <| IO.userError "distance"
            if d ≤ fresh then nearby := nearby+1 else old := old+1
          else if d ≤ t.available then window := window+1
    IO.println s!"{w},{states},{tests},{nearby+old},{nearby},{old},{tests-nearby-old-window},{window}"

end Experiments.NWTapeStudy
