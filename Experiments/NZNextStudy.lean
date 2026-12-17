import RCompress.Algorithms.Reservation.FrameCursor

namespace Experiments.NZNextStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Buffer
open RCompress.LZ.Reservation.Scheduled
open RCompress.Zstd RCompress.Zstd.SplitReplay RCompress.LZ.Reservation.Scheduled.Frames

def run : IO Unit := do
  IO.println "rule,window,limit,blocks,accepted,produced,credit,ceiling,slots,occupied"
  for rule in [WindowRule.rfc,.inclusive] do
    for w in [1,2,7,31,64,257,1024,131072,2^23] do
      let src : Sources := ⟨w,#[],rule⟩
      for limit in [0,1,15,64,127,256,1024,32768] do
        let target := Frames.ceiling src limit
        let mut a := Buffer.create (Strategy.terminal.plan target)
        let mut left := limit
        let mut count := 0
        let mut attempted := 0
        let mut prev := []
        let mut tracks := noTracks
        for size in [0,1,2,3,7,15,16,31,64,127,128,511] do
          attempted := attempted+1
          let block := Zstd.selectBlock false (List.replicate size (UInt8.ofNat count))
          let result := buffered src tracks a.ring prev.length left block
          let ref := part src.ctx tracks prev left block
          unless result.map (fun r => r.1.toList) == ref.map Prod.fst do throw <| IO.userError "block"
          let some (out,t) := result | break
          count := count+1
          tracks := t
          left := left-out.size
          a := Batch.push a out
          prev := prev++out.toList
          unless prev.length+left == limit && a.ring.retained == retain target prev &&
              a.ring.cells.size ≤ target do throw <| IO.userError "state"
        IO.println s!"{repr rule},{w},{limit},{attempted},{count},{prev.length},{left},{target},{a.ring.cells.size},{a.ring.used}"

end Experiments.NZNextStudy
