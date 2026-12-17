import RCompress.Algorithms.Reservation.ScheduledSingle

namespace Experiments.NZFrameStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Buffer
open RCompress.LZ.Reservation.Scheduled
open RCompress.Zstd RCompress.Zstd.SplitReplay RCompress.LZ.Reservation.Scheduled.Frames

def run : IO Unit := do
  IO.println "window,checks,passed,refused,hashed,declared,missingDictionary"
  for w in [7,32,128,1024,131072,2^23,2^23+1] do
    let mut tests := 0
    let mut ok := 0
    let mut hashed := 0
    let mut known := 0
    let mut missing := 0
    for n in [0,1,7,31] do
      let out := List.replicate n (UInt8.ofNat n)
      let b := Zstd.selectBlock true out
      let checksum := XXH.checksum out
      for id in [0,17] do
        for expected in [none,some n,some (n+1)] do
          for (flag,field) in [(false,none),(true,some checksum),(true,some (checksum+1)),(true,none)] do
            let h : Zstd.Header := ⟨w,id,expected,flag⟩
            let f := Frame.standard h [b] field
            for credit in [0,n,n+1] do
              let ref := decodeFrame Zstd.http credit f
              for s in [Strategy.terminal,.minimax,.powers] do
                let result := Frames.frame s Zstd.http credit f
                unless result == ref do throw <| IO.userError "frame"
                if result.isSome then ok := ok+1
                if flag then hashed := hashed+1
                if expected.isSome then known := known+1
                if id != 0 then missing := missing+1
                tests := tests+1
    IO.println s!"{w},{tests},{ok},{tests-ok},{hashed},{known},{missing}"

end Experiments.NZFrameStudy
