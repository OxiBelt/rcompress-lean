import RCompress.Algorithms.Reservation.FrameScheduled

namespace Experiments.NZReplayStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Buffer
open RCompress.LZ.Reservation.Scheduled
open RCompress.Zstd RCompress.Zstd.SplitReplay RCompress.LZ.Reservation.Scheduled.Frames

def run : IO Unit := do
  IO.println "w,profiles,requests,valid,refused,emitted"
  for w in [3,7,15,31,127,257,1024,131072,2^23] do
    let data := (List.range 15).map fun i => UInt8.ofNat (i*7+31)
    let raw := Zstd.selectBlock false data
    let lit : Block := ⟨false,2,5,[24,65,66,67,0]⟩
    let repeated := Zstd.selectBlock false (List.replicate 31 13)
    let missing : Block := ⟨true,2,4,[24,65,66,67]⟩
    let mut tests := 0
    let mut ok := 0
    let mut total := 0
    for bs in [[],[raw],[lit],[repeated],[lit,raw,repeated],[raw,lit,repeated,lit],
        [raw,repeated,missing],[missing,lit],List.replicate 15 lit] do
      for mode in [WindowRule.rfc,.inclusive] do
        for dict in [#[],#[1,2,3,4]] do
          let src : Sources := ⟨w,dict,mode⟩
          for credit in [0,1,3,7,14,15,31,45,49,64,129] do
            let expected := (Zstd.blocks src.ctx noTracks [] credit bs).map Prod.fst
            for s in [Strategy.terminal,.minimax,.powers] do
              let got := (Frames.payload s src noTracks credit bs).map Prod.fst
              unless got == expected do throw <| IO.userError "sequence"
              if let some xs := got then
                total := total+xs.length
                ok := ok+1
              tests := tests+1
    IO.println s!"{w},12,{tests},{ok},{tests-ok},{total}"

end Experiments.NZReplayStudy
