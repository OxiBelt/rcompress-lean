import RCompress.Algorithms.Reservation.ScheduledPart

namespace Experiments.NZPartStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Buffer
open RCompress.LZ.Reservation.Scheduled
open RCompress.Zstd RCompress.Zstd.SplitReplay RCompress.LZ.Reservation.Scheduled.Frames

def run : IO Unit := do
  IO.println "window,kind,blockSize,queries,valid,refused,bytes"
  let blocks : List Block := [
    ⟨false,0,3,[65,66,67]⟩,⟨false,1,31,[36]⟩,
    ⟨true,2,5,[24,65,66,67,0]⟩,⟨true,2,4,[24,65,66,67]⟩,
    ⟨true,2,2,[0,0]⟩,⟨true,2,2,[0,1]⟩,⟨true,3,1,[7]⟩]
  for w in [1,3,31,32,127,1024,32768,131072,2^23] do
    let src : Sources := ⟨w,#[7,8,9],.rfc⟩
    for b in blocks do
      let mut count := 0
      let mut ok := 0
      let mut total := 0
      for n in [0,1,2,3,7,15,31,64] do
        let h := (List.range n).map fun i => UInt8.ofNat (5*i)
        for k in [0,1,2,3,7,31,32,127] do
          let ceiling := Frames.ceiling src (n+k)
          let a := Scheduled.seed .minimax ceiling h
          let got := Zstd.SplitReplay.buffered src noTracks a.ring n k b
          let ref := part src.ctx noTracks h k b
          unless (got.map (fun r => r.1.toList)) == (ref.map Prod.fst) do
            throw <| IO.userError "block"
          if let some (x,_) := got then
            total := total+x.size
            ok := ok+1
          count := count+1
      IO.println s!"{w},{b.kind},{b.size},{count},{ok},{count-ok},{total}"

end Experiments.NZPartStudy
