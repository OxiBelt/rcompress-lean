import Checks.Common

namespace Checks
open RCompress Wire Container Experiments.Box

def frameFields : IO Unit := do
  for i in [:256] do
    let b := UInt8.ofNat i
    for part in [Part.whole,.first,.middle,.last] do
      let suffix := if i/2%2 = 1 then 3 :: List.replicate 32 0 else []
      let permitted := match part with
        | .whole => decide (i < 4)
        | .first => decide (i < 2)
        | .middle => i == 0
        | .last => i == 0 || i == 2
      verify "data flags" (((Flags.parser part).all (b::suffix)).isSome == permitted)
    let refBody : Bytes := if i%4 == 2 then 3 :: List.replicate 32 0 else [0]
    verify "dictionary flags" ((Ref.parser.all (b::refBody)).isSome == [0,1,2,4,5,6].contains i)
    verify "version" ((Frame.parse (Frame.put b [])).isSome == (i%4 == 0))
  for codec in [Codec.raw,.br 0,.br (2^63-1),.keep 256,.shared 33 [],.shared 12 exampleRefs] do
    verify "codec syntax" (Codec.parser.all codec.put == some codec)
  for invalid in [[4],[3,0,1,2,2],[1],[2,128],[3,0,1,3]] do
    verify "truncated or reserved codec" ((Codec.parser.all invalid).isNone)
  let prefixes := List.replicate 15 (Ref.mk false (.resource 0))
  let serial := Ref.mk true (.resource 0)
  let high := Codec.shared 3 (serial::prefixes)
  verify "maximum count" (Codec.parser.all high.put == some high)
  for illegal in [serial::serial::[],serial::serial::prefixes,prefixes ++ [⟨false,.chunk 5⟩]] do
    verify "dictionary count" ((Codec.parser.all (Codec.shared 3 illegal).put).isNone)
  for t in [-(2^63),-1,0,1,2^63-1] do
    verify "signed timestamp" ((MetaField.mtime t).micros == some t)
  verify "negative one" ((MetaField.mtime (-1)).data == List.replicate 8 255)
  let names := [named "data/ξ",MetaField.mtime 0,custom [1,2,3],custom [7]]
  verify "fields" (Metadata.parse .before (Metadata.put names) == some names)
  for role in [Role.after,.container] do
    verify "forbidden lowercase" ((Metadata.parse role (Metadata.put names)).isNone)
    verify "uppercase metadata" (Metadata.parse role (Metadata.put [custom []]) == some [custom []])
  let invalid : List (List MetaField) := [
    [named "x",named "x"],[.mtime 0,.mtime 1],
    [⟨105,100,[0xc0,0x80]⟩],[⟨109,116,[0]⟩],[⟨65,97,[]⟩],[⟨97,98,[]⟩],
    [⟨65,64,[]⟩],[⟨65,255,[]⟩]]
  for fields in invalid do
    verify "invalid metadata" ((Metadata.parse .before (Metadata.put fields)).isNone)
  for raw in [[65],[65,66],[65,66,2,42],[65,66,0,42]] do
    verify "incomplete metadata" ((Metadata.parse .before raw).isNone)
  for x in [0,1,127,128,255,16383,16384,2^56,2^63-1] do
    for y in [0,127,128,2^63-1] do
      let endRec : Footer := ⟨x,y⟩
      verify "footer" (Footer.parse endRec.put == some endRec)
      verify "excess footer" ((Footer.parse (0::endRec.put)).isNone)
      let dir : Directory := ⟨y,[⟨x,[0,0,2]⟩,⟨y,[1]⟩]⟩
      verify "directory" (Directory.parse dir.put == some dir)
      verify "truncated directory" ((Directory.parse dir.put.dropLast).isNone)
  let encoded := Frame.put 4 syntaxPieces
  let some f := Frame.parse encoded | throw <| IO.userError "all chunk types"
  verify "syntax round trip" (f == ⟨4,syntaxPieces.map Chunk.make⟩ && f.size == encoded.length)
  verify "frame offsets" (f.entries.map (·.offset) ==
    ((syntaxPieces.map (fun v => (Chunk.put v).length)).scanl (·+·) 5).dropLast)
  let some rf := Frame.parse redundant | throw <| IO.userError "redundant size"
  verify "distinct spellings" (rf.chunks == [⟨[0x85,0],5,
    .content ⟨.data .whole plainFlags,.br 0⟩ [2,2,0x80,0,0] []⟩])
  for bs in [[2,0,1],[1,11],[1,10],[2,9,128],[2,8,0],[1,2],[2,2,0],[4,8,0,2,0]] do
    verify "invalid piece" ((Frame.parse (Frame.signature ++ 0::bs)).isNone)
  let pads := Frame.signature ++ 0::List.replicate 8192 0
  verify "many one-byte chunks" ((Frame.parse pads).map (·.entries.length) == some 8192)
  IO.println "Shared container syntax, exact offsets, metadata, directory and footer passed"

end Checks
