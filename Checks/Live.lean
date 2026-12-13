import Checks.Common

namespace Checks
open RCompress LZ Wire Deflate

def checkLive (raw xs : Bytes) : IO Nat := do
  let suffix : Bytes := [128,231,90,255,4,88,2,1,234]
  let input := raw++suffix
  let m := Live.parser .complete
  let (.done ts tail,stats) := Live.tokens .complete 8 input
    | throw <| IO.userError "no complete stream"
  verify "raw wire" (tail == suffix && stats.peak ≤ 64 &&
    Live.decode 1 xs.length raw == some xs && Live.decode 8 xs.length raw == some xs &&
    (Live.decode 8 xs.length input).isNone)
  for e in [Tape.serialEngine,Tape.splitEngine,Tape.vectorEngine 16] do
    verify "replay and suffix" (Live.parse .complete 8 e 32768 [] xs.length input == some (xs,suffix))
  for i in [:input.length+1] do
    let first := m.bulk 1 Live.initial (input.take i)
    let .done us rest := first.follow (m.bulk 8) (input.drop i)
      | throw <| IO.userError "split completion"
    verify "split tokens" (us == ts && rest == suffix)
    if i < raw.length then
      let .more _ c := first | throw <| IO.userError "proper prefix"
      verify "pending size" (c.pending.length ≤ 56 && c.state.phase < 8)
  let mut count := 0
  for i in [:raw.length] do
    for b in [:8] do
      let bad := raw.modify i (· ^^^ (1 <<< UInt8.ofNat b))
      for rule in [Dynamic.Rule.complete,.canonical] do
        verify "reader equivalence" (Live.parse rule 8 Tape.splitEngine 32768 [] 512 bad ==
          readStream rule 32768 [] 512 bad)
        count := count+1
  return count

def liveParser : IO Unit := do
  let cyclic : Bytes := (List.replicate 7 [97,98,99,100,101,102,103]).flatten
  let mut cases := 0
  for (raw,xs) in [([3,252],[]),(Experiments.Headers.emptyBlock,[]),
      (Experiments.MixedBlocks.raw,Experiments.MixedBlocks.plain),(store [9,8,7],[9,8,7]),
      (Training.raw (LZ.greedy limits [] cyclic),cyclic),
      (serializeFixed [.lit 1,.copy 1 258],List.replicate 259 1),
      (Split.serialize (Split.Trap.option (.plain Split.Trap.mid)),Split.Trap.input)] do
    cases := cases + (← checkLive raw xs)
  for wide in [false,true] do
    let data := Live.Large.block wide
    let parser := Live.parser .complete
    verify "large header reaches bound" ((Live.Large.header wide).length == (if wide then 2297 else 2283))
    for i in [:data.length+1] do
      let first := parser.bulk 1 Live.initial (data.take i)
      match first.follow (parser.bulk 8) (data.drop i) with
      | .done [] [] => pure ()
      | _ => throw <| IO.userError "long header split"
  let dict := List.replicate 32768 (42 : UInt8)
  let coded := serializeFixed [.copy 32768 258]
  for (window,budget) in [(32768,258),(32767,258),(32768,257),(256,0)] do
    verify "negotiated history" (Live.parse .complete 8 Tape.splitEngine window dict budget coded ==
      readStream .complete window dict budget coded)
  for n in [0,1,65534,65535,65536] do
    let xs := List.replicate n (3 : UInt8)
    verify "stored edge" (Live.decode 8 n (store xs) == some xs)
  IO.println s!"incremental syntax, every opening, raw boundaries and {cases} single-bit comparisons passed"

end Checks
