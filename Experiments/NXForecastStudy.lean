import RCompress.Algorithms.Reservation.BinaryPredecessor
import RCompress.Algorithms.Reservation.UniformSchedule
import RCompress.Algorithms.Reservation.ForecastRelease

namespace Experiments.NXForecastStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Buffer
open RCompress.LZ.Reservation.Buffer.Batch

def run : IO Unit := do
  IO.println "w,plan,packets,bytes,slots,requests,peak,largestPacket,actualChecks"
  for w in [0,1,7,127,257,32768,131072,2^23,2^24-16,2^62-16] do
    for (label,plan) in [("rounded",Joint.schedule 2 3 1 w),("terminal",Inverse.Binary.schedule w)] do
      let a := Buffer.create plan
      for n in [1,2,3,7,8,16,32,64,128] do
        let total := w+w/2+1
        let lengths := (List.range n).map fun i => total/n+(if i < total%n then 1 else 0)
        let fee := forecast a.control 0 lengths
        let mut checked := 0
        if w ≤ 32768 then
          for value in [(0 : UInt8),173,255] do
            let inputs := lengths.map (fun k => Array.replicate k value)
            unless fee == Batch.cost a inputs do throw <| IO.userError "forecast"
            checked := checked+1
        unless lengths.sum == total && fee.slots ≤ plan.sum && fee.requests ≤ plan.sum+total do
          throw <| IO.userError "budget"
        IO.println s!"{w},{label},{n},{total},{fee.slots},{fee.requests},{fee.peak},{(total+n-1)/n},{checked}"

end Experiments.NXForecastStudy
