import Checks.Common

namespace Checks
open RCompress Wire Gzip

def scans : IO Unit := do
  let mut cuts := 0
  let mut mutations := 0
  for flag in [:32] do
    let h := Experiments.OptionalHeaders.metadata flag false
    let data := h.bytes ++ [129,72,220]
    for i in [:data.length+1] do
      let (phase,tail) := Skip.Compact.feed Skip.Compact.start (data.take i)
      let (z,last) := Skip.Compact.feed phase (tail++data.drop i)
      verify "reversible checkpoint" (z == Gate.accept () && last == [129,72,220])
      if i < h.bytes.length then
        let .need key := phase | throw <| IO.userError "premature completion"
        verify "checkpoint and bound" (key.toNat < Skip.numbered.count && (Skip.Compact.decode key).isSome)
      cuts := cuts+1
    for i in [:h.bytes.length] do
      for bit in [:8] do
        let xs := data.modify i (· ^^^ (1 <<< UInt8.ofNat bit))
        let reference := (readHeader xs).map (fun v => ((),v.2))
        verify "optional header" (Skip.scanner.read xs == reference &&
           Skip.Compact.scanner.read xs == reference &&
           Scanner.finish (Skip.Compact.feed Skip.Compact.start xs) == reference)
        mutations := mutations+1
  verify "impossible number" ((Skip.Compact.decode (BitVec.ofNat 57 (2^57-1))).isNone)
  let h := Experiments.OptionalHeaders.metadata 31 true
  let bytes := h.bytes
  verify "full optional count" (bytes.length == 196625)
  for i in [1,4,9,10,11,32768,65546,65547,65548,131084,131085,196622,196624,196625] do
    let (phase,tail) := Skip.Compact.feed Skip.Compact.start (bytes.take i)
    let (final,after) := Skip.Compact.feed phase (tail++bytes.drop i)
    verify "long field across cuts" (final == Gate.accept () && after.isEmpty)
  let dict := Experiments.Wrappers.dictionary
  let v := Experiments.Wrappers.seeded
  for preset in [none,some dict,some [1,2,3]] do
    let ok := ((Zlib.Opening.scanner preset).read v).isSome
    verify "preset agreement" (ok == (preset == some dict))
  IO.println s!"checked {cuts} saved header cuts and {mutations} optional-field comparisons"

end Checks
