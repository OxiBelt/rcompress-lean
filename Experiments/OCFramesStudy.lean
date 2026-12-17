import RCompress.Algorithms.Reservation.ScheduledSamples
import RCompress.Algorithms.Reservation.CompactFrames

namespace Experiments.OCFramesStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.Zstd RCompress.Zstd.SplitReplay RCompress.LZ.Reservation.Scheduled.Frames

def run : IO Unit := do
  IO.println "name,input,output,exact,short,checksum,series"
  let license := (← IO.FS.readBinFile "LICENSE").data.toList
  for test in Scheduled.Frames.Control.samples do
    let wire := test.wire
    let data := Scheduled.Frames.Control.expected test license
    let n := data.length
    let bad := wire.set (wire.length-1) (wire.getLast! ^^^ 1)
    let mut ok := 0
    let mut low := 0
    let mut invalid := 0
    let mut joined := 0
    for s in [Scheduled.Strategy.terminal,.minimax,.powers] do
      let run := Compact.Zstd.decode s RCompress.Zstd.http
      unless run n wire == some data do throw <| IO.userError "bytes"
      ok := ok+1
      if n > 0 then
        unless (run (n-1) wire).isNone do throw <| IO.userError "short"
        low := low+1
      unless (run n bad).isNone do throw <| IO.userError "checksum"
      invalid := invalid+1
      unless run (n+n) (wire++wire) == some (data++data) do throw <| IO.userError "frames"
      joined := joined+1
    IO.println s!"{test.label},{wire.length},{n},{ok},{low},{invalid},{joined}"

end Experiments.OCFramesStudy
