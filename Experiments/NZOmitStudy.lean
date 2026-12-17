import RCompress.Algorithms.Reservation.FrameRestriction

namespace Experiments.NZOmitStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Buffer
open RCompress.LZ.Reservation.Scheduled
open RCompress.Zstd RCompress.Zstd.SplitReplay RCompress.LZ.Reservation.Scheduled.Frames

def run : IO Unit := do
  IO.println "dictionary,missing,credit,attempts,oversized,ordinary,success"
  for name in [0,1,7,1000,65536] do
    for credit in [0,1,31,255,1024] do
      let mut n := 0
      let mut over := 0
      let mut ok := 0
      for declared in [none,some 0,some 1,some 7,some 31,some 241,some (credit+1),some (2^40)] do
        let h : Zstd.Header := ⟨1024,name,declared,false⟩
        for size in [0,1,7,31,241] do
          let bs := [Zstd.selectBlock true (List.replicate size 42)]
          let output := Zstd.decodeFrame Zstd.http credit (.standard h bs none)
          if !(decide (Frames.admitted h credit)) then
            unless output.isNone do throw <| IO.userError "admission"
            over := over+1
          if output.isSome then ok := ok+1
          n := n+1
      IO.println s!"{name},{(Zstd.chooseDictionary Zstd.http name).isNone},{credit},{n},{over},{n-over},{ok}"

end Experiments.NZOmitStudy
