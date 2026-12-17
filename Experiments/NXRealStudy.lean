import RCompress.Algorithms.Reservation.BinaryPredecessor
import RCompress.Algorithms.Reservation.UniformSchedule
import RCompress.Algorithms.Reservation.ScheduledControls

namespace Experiments.NXRealStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Buffer
open RCompress.LZ.Reservation.Buffer.Batch

def run : IO Unit := do
  IO.println "profile,w,policy,distance,group,bytes,matches,packets,slots,serialSlots,work,serialWork,peak,largestPacket"
  for (label,w,n) in [("small",127,97),("deflate",32768,258),("frame",131072,1024),
      ("http",2^23,1024),("brotli",2^24-16,1024)] do
    let p : Limits := ⟨w,3,n⟩
    for (kind,plan) in [("online",Joint.schedule 2 3 1 w),("terminal",Inverse.Binary.schedule w)] do
      for d in [1,3,7,31] do
        let h := (List.range d).map fun i => UInt8.ofNat (i*123+11)
        let a := Buffer.start plan h
        let src := List.replicate 128 (Token.copy d n)
        let expected := (List.range (128*n)).map fun i => UInt8.ofNat ((i%d)*123+11)
        for step in [1,4,16,64,128] do
          let chunks := List.replicate (128/step) (src.take step)
          let .ok (bytes,b,left) := Batch.sequence p a (128*n) chunks |
            throw <| IO.userError "match sequence"
          let source := expected.toArray
          let pieces := (List.range (128/step)).map (fun i =>
            (source.extract (i*step*n) ((i+1)*step*n)))
          let cost := Batch.cost a pieces
          let serial := b.control.bill.writes-a.control.bill.writes
          unless bytes == expected && left == 0 && b.ring.retained == retain w (h++expected) &&
              cost.slots ≤ serial && cost.requests ≤ serial+bytes.length &&
              cost.peak ≤ b.control.bill.peak do throw <| IO.userError "result"
          IO.println s!"{label},{w},{kind},{d},{step},{bytes.length},128,{chunks.length},{cost.slots},{serial},{cost.requests},{serial+bytes.length},{cost.peak},{step*n}"

end Experiments.NXRealStudy
