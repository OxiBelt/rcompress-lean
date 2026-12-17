import RCompress.Algorithms.Reservation.ScheduledSamples

namespace Experiments.NZCasesStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Buffer
open RCompress.LZ.Reservation.Scheduled
open RCompress.Zstd RCompress.Zstd.SplitReplay RCompress.LZ.Reservation.Scheduled.Frames

def run : IO Unit := do
  IO.println "sample,wire,decoded,window,knownSize,blocks,raw,rle,compressed,strategies,exact,short,truncated,checksum"
  let license := (← IO.FS.readBinFile "LICENSE").data.toList
  for c in Frames.Control.samples do
    let xs := Frames.Control.expected c license
    let input := c.wire
    let some [Frame.standard h bs _] := readSeries (input.length/8) input |
      throw <| IO.userError s!"header {c.label}"
    let mut yes := 0
    let mut below := 0
    let mut short := 0
    let mut crc := 0
    for s in [Strategy.terminal,.minimax,.powers] do
      let run := Frames.decode s Zstd.http
      unless run xs.length input == some xs do throw <| IO.userError s!"payload {c.label}"
      yes := yes+1
      if xs.length > 0 then
        unless (run (xs.length-1) input).isNone do throw <| IO.userError "credit"
        below := below+1
      unless (run xs.length input.dropLast).isNone do throw <| IO.userError "prefix"
      short := short+1
      let bad := input.set (input.length-1) (input.getLast! ^^^ 1)
      unless h.checksum && (run xs.length bad).isNone do throw <| IO.userError "checksum"
      crc := crc+1
    let count := fun kind => (bs.filter (fun b => b.kind == kind)).length
    IO.println s!"{c.label},{input.length},{xs.length},{h.window},{h.content.isSome},{bs.length},{count 0},{count 1},{count 2},3,{yes},{below},{short},{crc}"

end Experiments.NZCasesStudy
