import RCompress.Algorithms.Reservation.BinaryPredecessor
import RCompress.Algorithms.Reservation.UniformSchedule
import RCompress.Algorithms.Reservation.BatchAggregate

namespace Experiments.NXTotalStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Buffer
open RCompress.LZ.Reservation.Buffer.Batch

def run : IO Unit := do
  IO.println "window,policy,packetSize,bytes,packets,slots,serialSlots,writeRequests,serialRequests,peak,serialPeak"
  for w in [0,1,7,16,31,32,127,256,511,4096,32768] do
    for (name,plan) in [("terminal",Inverse.Binary.schedule w),("online",Joint.schedule 2 3 1 w)] do
      for width in [1,3,7,16,31,64,128,257,1024,4096,32768,65536] do
        let n := w+43
        let k := (n+width-1)/width
        if k > 1024 then continue
        let xs := (List.range k).map fun j => Array.replicate (min width (n-j*width)) (UInt8.ofNat j)
        let a := Buffer.create plan
        let b := pushAll a xs
        let c := Batch.cost a xs
        let serial := atDemand w plan
        unless c.slots ≤ serial.writes && c.requests ≤ c.slots+n && c.peak ≤ serial.peak &&
            b.control.bill == serial && b.ring.retained == retain w (flatten xs) do
          throw <| IO.userError "bound"
        IO.println s!"{w},{name},{width},{n},{k},{c.slots},{serial.writes},{c.requests},{serial.writes+n},{c.peak},{serial.peak}"

end Experiments.NXTotalStudy
