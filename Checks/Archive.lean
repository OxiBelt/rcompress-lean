import Checks.Common

namespace Checks
open RCompress Container Experiments.Box

def archive : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "Brotli data"
  let key := Highway.packet ((List.range 32).map UInt8.ofNat)
  let p : Policy := {key := some key}
  for variant in [Convention.main,.ordering] do
    let policy := {p with profile.convention := variant}
    for n in [0,1,2,3,4,5,6,7,8,9,10,11,18,100,123,124,125,126,127,128,5039,65536] do
      let raw := List.replicate n 60
      let compact := Store.compact policy.profile raw
      let best := Store.encode policy.profile raw
      let indexed := Store.complete policy.profile raw
      verify "wrapper selection" (best.length ≤ compact.length)
      for f in [compact,best,indexed] do
        verify "container output" (unpack policy s n f == some [raw])
        if n > 0 then verify "cap" ((extract policy s (n-1) f).isNone)
  let all := annotated key
  let bill := charge all
  let full := Builder.emit p.profile all
  let some result := extract p s bill full | throw <| IO.userError "annotated stream"
  verify "expected metadata" (result.notes.length == 5 && result.visible == [visibleData])
  let some frame := inspect p.profile full | throw <| IO.userError "archive framing"
  let tags := frame.chunks.map fun c => match c.value with
    | .padding _ => 0
    | .content h _ _ => h.kind.code
    | .directory _ => 9
    | .footer _ => 10
  verify "all eleven tags" ((List.range 11).all (tags.contains ·))
  verify "exact budget" (bill == 56 && declared frame.entries == bill)
  for credit in List.range (bill+3) ++ [128,65536,2^32] do
    let expected := if credit < bill then none else some result
    verify "exact threshold" (extract p s credit full == expected && preflight p s credit full == expected)
  verify "metadata costs credit" ((extract p s (bill-1) full).isNone)
  verify "unkeyed checksum" ((extract {} s bill full).isNone)
  verify "wrong checksum key" ((extract {key := some Highway.first} s bill full).isNone)
  verify "directory mismatch" ((extract p s 500 (Frame.put 4 syntaxPieces)).isNone)
  for i in [:full.length] do
    verify "truncated extended" ((extract p s bill (full.take i)).isNone)
  let word := Experiments.Interrupt.five
  for cut in [:12] do
    for left in [:6] do
      let expected := if cut < 10 then left == 0 else if cut == 10 then decide (left ≤ 2) else true
      let pair := keepPair word cut left (5-left)
      let answer := unpack p s 5 pair
      verify "time of output" (answer == if expected then some [visibleData] else none)
      let split := keepPair word cut left (5-left) true
      verify "across resources" (unpack p s 5 split == if expected then
        some [visibleData.take left,visibleData.drop left] else none)
  let early := keepPair word 10 2 3
  verify "declared sum short" ((extract p s 5 (keepPair word 10 2 2)).isNone)
  verify "declared sum long" ((extract p s 8 (keepPair word 10 2 4)).isNone)
  verify "wrong raw origin" ((extract p s 8 (Frame.put 0
    [data .first [1],data .last word (.keep 5)])).isNone)
  verify "trailing output" ((extract p s 8 (early ++ [1,10])).isNone)
  let tiny : Bytes := [97,98,99,100]
  let wanted := LZ.periodic tiny 4 19
  let repeated := rawRepeat tiny 19
  verify "implicit output excludes hidden resource" (unpack p s 23 repeated == some [wanted])
  verify "hidden credit" ((extract p s 22 repeated).isNone)
  let reference (r : Container.Ref) := data .whole (Shared.One.emit 19 4 19) (.shared 19 [r])
  let hidden := data .whole tiny .raw hiddenFlags
  let earlyPart := data .first tiny .raw hiddenFlags
  let sameChunk := Builder.emit {} [earlyPart,data .last [],reference ⟨false,.chunk 5⟩]
  verify "chunk pointer" (unpack p s 23 sameChunk == some [wanted])
  let serial := Experiments.SharedVectors.custom
  let serialized := data .whole serial.put .raw hiddenFlags
  let customRef := data .whole (Shared.One.emit 6 1 4) (.shared 6 [⟨true,.resource 5⟩])
  verify "serialized custom" (unpack p s 400 (Builder.emit {} [serialized,customRef]) ==
    some ["(ijkl)".toUTF8.toList])
  let remote := Builder.emit {} [reference ⟨false,.hash (Highway.digest key tiny)⟩]
  let provider := {p with external := fun _ => some tiny}
  verify "external supplied" (unpack provider s 19 remote == some [wanted])
  verify "external absent" ((extract p s 19 remote).isNone)
  verify "external mismatch" ((extract {p with external := fun _ => some []} s 19 remote).isNone)
  verify "future pointer" ((extract p s 500 (Builder.emit {} [reference ⟨false,.chunk 20⟩,hidden])).isNone)
  verify "cycle" ((extract p s 500 (Builder.emit {} [reference ⟨false,.resource 5⟩])).isNone)
  let bad := [hidden,metadata .metadata [named "first"],data .whole [1],
    metadata (.repeated false) [named "wrong"]]
  verify "wrong copied name" ((extract p s 500 (Builder.emit {} bad)).isNone)
  let fresh := data .whole (Brotli.directStore [1]) (.br 1)
  let illegal := Piece.item ⟨.repeated false,.keep 0⟩ []
  verify "repeat inherited data" ((extract p s 500 (Builder.emit {} [
    metadata .metadata [],fresh,illegal])).isNone)
  let large := data .whole (Shared.windowStore ⟨62,true⟩ [1,2,3]) (.shared 3 [])
  verify "large shared" (unpack p s 3 (Builder.emit {} [large]) == some [[1,2,3]])
  IO.println s!"Shared container extraction, all tags, {bill} decoded bytes, 144 keep boundaries passed"

end Checks
