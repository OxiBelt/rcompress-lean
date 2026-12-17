import RCompress.Algorithms.Reservation.GrowthDynamic
import RCompress.Algorithms.Reservation.CompactInflate

namespace Experiments.OCInflateStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Scheduled

def run : IO Unit := do
  IO.println "batch,copies,wire,decoded,btype,positive,short,suffix,refusedTail"
  for batch in [63,127,128,129,256] do
    let copies := 2*batch+2
    let ts := Token.lit 71 :: List.replicate copies (.copy 1 258)
    let xs := List.replicate (1+copies*258) (71 : UInt8)
    let raw := RCompress.Deflate.Training.raw ts
    let kind := ((raw.headD 0).toNat/2)%4
    let mut ok := 0
    let mut low := 0
    let mut tail := 0
    let mut refused := 0
    for s in [Strategy.terminal,.minimax,.powers] do
      let run := Compact.Deflate.inflate s batch 8
      unless run xs.length raw == some xs do throw <| IO.userError "raw"
      ok := ok+1
      unless (run (xs.length-1) raw).isNone do throw <| IO.userError "short"
      low := low+1
      let stream := raw++[17,18,19]
      unless Compact.Deflate.parse s batch .complete 8 32768 [] xs.length stream ==
          some (xs,[17,18,19]) do throw <| IO.userError "suffix"
      tail := tail+1
      unless (run xs.length stream).isNone do throw <| IO.userError "surplus"
      refused := refused+1
    IO.println s!"{batch},{copies},{raw.length},{xs.length},{kind},{ok},{low},{tail},{refused}"

end Experiments.OCInflateStudy
