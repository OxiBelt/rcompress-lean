import RCompress.Algorithms.Reservation.CompleteOracle
import RCompress.Algorithms.Reservation.UniformSchedule
import RCompress.Algorithms.Reservation.SplitCosts

namespace Experiments.NXSplitStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Buffer
open RCompress.LZ.Reservation.Buffer.Batch

def run : IO Unit := do
  IO.println "w,bytes,prior,partitions,queries,slotsStrict,requestsStrict,peakStrict,chargedOutput"
  for w in [0,1,2,3,4,7,8,15,31,64] do
    let plan := Joint.schedule 2 3 1 w
    for n in [0,1,2,3,5,7,10,11] do
      let body := (Array.range n).map fun i => UInt8.ofNat (i*137+5)
      let cuts := schedules n
      for m in [0,1,w/2,w,w+3] do
        let a := Buffer.start plan (List.replicate m 0)
        let best := Batch.cost a [body]
        let expected := Batch.push a body
        let mut slots := 0
        let mut requests := 0
        let mut peak := 0
        let mut checks := 0
        for layout in cuts do
          let mut base := 0
          let mut xs := []
          for k in layout.reverse do
            xs := body.extract base k::xs
            base := k
          let chunks := xs.reverse
          let q := Batch.cost a chunks
          let b := pushAll a chunks
          let original := max a.control.bill.held q.peak
          unless expected.control == b.control && expected.ring.retained == b.ring.retained &&
              best.slots ≤ q.slots && best.requests ≤ q.requests && best.peak ≤ original do
            throw <| IO.userError "optimal"
          if best.slots < q.slots then slots := slots+1
          if best.requests < q.requests then requests := requests+1
          if best.peak < original then peak := peak+1
          checks := checks+1
        IO.println s!"{w},{n},{m},{cuts.length},{checks},{slots},{requests},{peak},{body.size}"

end Experiments.NXSplitStudy
