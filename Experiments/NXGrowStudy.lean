import RCompress.Algorithms.Reservation.UniformSchedule
import RCompress.Algorithms.Reservation.DirectWindow

namespace Experiments.NXGrowStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Buffer
open RCompress.LZ.Reservation.Buffer.Batch

def run : IO Unit := do
  IO.println "w,inputs,growth,inPlace,simulatedReads,identicalPhysical,differentPhysical"
  for w in [0,1,2,3,7,8,15,16,31,64,127,257,511] do
    let plan := Joint.schedule 2 3 1 w
    let mut cases := 0
    let mut grows := 0
    let mut checked := 0
    let mut identical := 0
    for size in [0,1,2,3,w/2,w-1,w,w+1,2*w+5] do
      let h := (List.range size).map fun i => UInt8.ofNat (3*i+1)
      let state := Buffer.start plan h
      for n in [0,1,2,3,w/2,w-1,w,w+1,2*w+3] do
        let t := (stage state).append ((List.range n).map fun j => UInt8.ofNat (5*j+7))
        let a := Batch.release state.control t
        let b := Buffer.commit state.control t
        unless a.control == b.control && a.ring.retained == b.ring.retained do
          throw <| IO.userError "result"
        for d in [0:w+2] do
          unless Buffer.lookup a d == Buffer.lookup b d do throw <| IO.userError "read"
          checked := checked+1
        if state.ring.cells.size < a.ring.cells.size then grows := grows+1
        if a.ring == b.ring then identical := identical+1
        cases := cases+1
    IO.println s!"{w},{cases},{grows},{cases-grows},{checked},{identical},{cases-identical}"

end Experiments.NXGrowStudy
