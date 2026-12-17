import RCompress.Algorithms.Reservation.CompressedSeries

namespace Experiments.NZStreamStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Buffer
open RCompress.LZ.Reservation.Scheduled
open RCompress.Zstd RCompress.Zstd.SplitReplay RCompress.LZ.Reservation.Scheduled.Frames

def run : IO Unit := do
  IO.println "first,second,input,output,positive,short,packetChecks,checksumRejected"
  let license := (← IO.FS.readBinFile "LICENSE").data.toList
  let items := Frames.Control.samples
  for a in items do
    for b in items do
      if a.repeatCount > 1 || b.repeatCount > 1 then
        if a.label != b.label && b.label != "7" then continue
      let body := Frames.Control.expected a license ++ Frames.Control.expected b license
      let wire := a.wire ++ b.wire
      let n := body.length
      let mut accept := 0
      let mut short := 0
      let mut cuts := 0
      let mut fail := 0
      let corrupt := wire.set (wire.length-1) (wire.getLast! ^^^ 8)
      for s in [Strategy.terminal,.minimax,.powers] do
        let read := Frames.decode s Zstd.http
        unless read n wire == some body do throw <| IO.userError "series"
        accept := accept+1
        if 0 < n then
          unless (read (n-1) wire).isNone do throw <| IO.userError "budget"
          short := short+1
        unless (read n corrupt).isNone do throw <| IO.userError "check"
        fail := fail+1
      if n ≤ 4096 then
        for i in [0,1,3,a.wire.length-1,a.wire.length,a.wire.length+1,wire.length-1,wire.length] do
          let parts := [wire.take i,[],wire.drop i]
          unless Zstd.Incremental.file Zstd.http n parts == some body do
            throw <| IO.userError "cut"
          cuts := cuts+1
      IO.println s!"{a.label},{b.label},{wire.length},{n},{accept},{short},{cuts},{fail}"

end Experiments.NZStreamStudy
