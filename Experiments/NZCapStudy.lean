import RCompress.Algorithms.Reservation.FrameAllowance

namespace Experiments.NZCapStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Buffer
open RCompress.LZ.Reservation.Scheduled
open RCompress.Zstd RCompress.Zstd.SplitReplay RCompress.LZ.Reservation.Scheduled.Frames

def run : IO Unit := do
  IO.println "declared,attempts,smaller,zeroAllowance,decoded,refused,unchanged"
  for declaration in [none,some 0,some 1,some 7,some 31,some 127,some 255,some 65535,some (2^62)] do
    let mut count := 0
    let mut lower := 0
    let mut empty := 0
    let mut accepted := 0
    for actual in [0,1,3,7,16,31,127,255] do
      let body := List.replicate actual (65 : UInt8)
      let h : Zstd.Header := ⟨1024,0,declaration,false⟩
      let frame := Frame.standard h [Zstd.selectBlock true body] none
      for credit in [0,1,7,16,31,127,255,256,65535] do
        let small := Frames.allowance declaration credit
        let full := Zstd.decodeFrame Zstd.http credit frame
        let limited := Zstd.decodeFrame Zstd.http small frame
        unless limited == full && small ≤ credit do throw <| IO.userError "allowance"
        if small < credit then lower := lower+1
        if small == 0 then empty := empty+1
        if full.isSome then accepted := accepted+1
        count := count+1
    let name := match declaration with | none => "absent" | some n => toString n
    IO.println s!"{name},{count},{lower},{empty},{accepted},{count-accepted},{count}"

end Experiments.NZCapStudy
