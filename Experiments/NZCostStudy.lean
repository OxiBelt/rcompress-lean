import RCompress.Algorithms.Reservation.ForecastRelease
import RCompress.Algorithms.Reservation.FrameReservations

namespace Experiments.NZCostStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Buffer
open RCompress.LZ.Reservation.Scheduled
open RCompress.Zstd RCompress.Zstd.SplitReplay RCompress.LZ.Reservation.Scheduled.Frames

def run : IO Unit := do
  IO.println "window,credit,blocks,size,policy,emitted,historyLimit,materialized,ringWrites,peak,finalSkipped"
  for w in [1024,32768,131072,2^23] do
    let src : Sources := ⟨w,#[],.rfc⟩
    for count in [1,2,7,16] do
      for n in [0,1,31,257,1024,4096] do
        if w < n then continue
        let credit := n*count
        let chunks := (List.range count).map fun i => Array.replicate n (UInt8.ofNat i)
        let blocks := chunks.zipIdx.map fun (bytes,i) => Zstd.selectBlock (i+1 == count) bytes.toList
        for s in [Strategy.terminal,.minimax,.powers] do
          let target := Frames.ceiling src credit
          let some (out,_) := Frames.payload s src noTracks credit blocks |
            throw <| IO.userError "decode"
          let root := Buffer.create (s.plan target)
          let price := Batch.cost root chunks.dropLast
          let projected := Batch.forecast root.control 0 (List.replicate (count-1) n)
          unless out == Batch.flatten chunks && price == projected && price.slots ≤ 4*target &&
              price.requests ≤ price.slots+n*(count-1) && price.peak ≤ 3*target do
            throw <| IO.userError "trace"
          IO.println s!"{w},{credit},{count},{n},{repr s},{out.length},{target},{price.slots},{price.requests},{price.peak},{n}"

end Experiments.NZCostStudy
