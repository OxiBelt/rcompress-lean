import Checks.Common

namespace Checks
open RCompress Deflate Streaming LZ

def sameReply (u v : Reply) : Bool :=
  match u,v with
  | .error a,.error b => a == b
  | .done x a h,.done y b k => x == y && a == b && h == k
  | .more x a,.more y b => x == y && a.left == b.left &&
    a.mark.held == b.mark.held && a.history.retained == b.history.retained
  | _,_ => false

def splitWire (input : Bytes) (budget : Nat) : IO Nat := do
  let whole := Streaming.run {} [] budget input
  let mut comparisons := 0
  for i in [:input.length+1] do
    let tail := input.drop i
    for j in [:tail.length+1] do
      let chunks : List Flow.Chunk := [
        ⟨input.take i,1,Tape.serialEngine⟩,
        ⟨tail.take j,2,Tape.vectorEngine 3⟩,
        ⟨tail.drop j,8,Tape.splitEngine⟩]
      let parts := Streaming.receive {} [] budget chunks
      verify "fused split" (sameReply whole parts)
      comparisons := comparisons+1
  return comparisons

def wireReplay : IO Unit := do
  let copy := serializeFixed [.copy 1 3]
  let invalid := [7,0,0,0,0,0]
  let firstBad := Wire.pack (fixedBlock false [.copy 1 3] ++ List.replicate 100 true)
  let mut total := 0
  for raw in [[3,0],[3,0,9,8],[],[3],store [3,7,9],copy,invalid,firstBad,
      Experiments.Headers.emptyBlock,Experiments.MixedBlocks.raw] do
    for limit in [0,13] do total := total + (← splitWire raw limit)
  verify "credit precedence" (sameReply (Streaming.run {} [] 2 firstBad) (.error .outputLimit))
  verify "bad distance precedes syntax" (sameReply (Streaming.run {} [] 3 firstBad) (.error .badHistory))
  verify "known bad" (sameReply (Streaming.run {} [] 0 invalid) (.error .syntaxError))
  for n in [0,1,2,4,17,64] do
    let full := 1+1032*n
    let .more [65] ready := Streaming.feed {} (Streaming.start {} [] full) Peak.preamble
      | throw <| IO.userError "first literal"
    let .more bytes last := Streaming.feed {} ready (Peak.burst n)
      | throw <| IO.userError "aligned copies"
    verify "attained packet bound" (bytes == List.replicate (1032*n) 65 && last.left == 0)
    verify "end" (sameReply (Streaming.feed {} last [0,44]) (.done [] 0 [44]))
    verify "credit" (sameReply (Streaming.run {} [] (full-1) (Peak.raw n)) (.error .outputLimit))
  for size in [0,1,127,255,256,32768] do
    let h := List.replicate size 65
    for window in [0,1,256,32768] do
      let raw := serializeFixed [.copy (max 1 size) 4]
      let c : Streaming.Config := {window}
      verify "distance policy" ((Streaming.run c h 4 raw).extract == readStream .complete window h 4 raw)
  IO.println s!"checked {total} fused three-packet schedules, error order and exact output ceiling"

end Checks
