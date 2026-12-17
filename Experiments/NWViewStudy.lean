import RCompress.Algorithms.Reservation.BinaryPredecessor
import RCompress.Algorithms.Reservation.UniformSchedule
import RCompress.Algorithms.Reservation.ReserveLookup

namespace Experiments.NWViewStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Buffer

def run : IO Unit := do
  IO.println "w,inputs,states,queries,valid,refusals,capacityDifference"
  for w in [0,1,2,3,4,7,8,15,16,31,63,64,127,257] do
    let make := fun n => (List.range n).map (fun i => UInt8.ofNat (i*17+3+i/7))
    let mut total := 0
    let mut live := 0
    let mut differs := 0
    let inputs := [0,1,2,w/2,w-1,w,w+1,2*w,3*w+5]
    for k in inputs do
      let h := make k
      let a := Buffer.start (Joint.schedule 2 3 1 w) h
      let b := Buffer.start (Inverse.Binary.schedule w) h
      if a.ring.cells.size != b.ring.cells.size then differs := differs+1
      unless a.ring.retained == retain w h && b.ring.retained == retain w h do
        throw <| IO.userError "retention"
      for d in [0:w+4] do
        let expected := if 0 < d && d ≤ w && d ≤ k then h[k-d]? else none
        unless Buffer.lookup a d == expected && Buffer.lookup b d == expected do
          throw <| IO.userError "lookup"
        total := total+1
        if expected.isSome then live := live+1
    IO.println s!"{w},{inputs.length},{inputs.length*2},{total},{live},{total-live},{differs}"

end Experiments.NWViewStudy
