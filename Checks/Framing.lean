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

def frameLayout : IO Unit := do
  let core : List Piece := [
    metadata .global [custom []],.padding 0,metadata .metadata [named "a"],
    .padding 8,data .first [2],data .middle [],.padding 1,data .last [3],
    metadata .post [custom []],data .whole [],
    metadata (.repeated false) [named "a"],metadata (.repeated true) []]
  for variant in [Convention.main,.ordering] do
    let p : Profile := {convention := variant}
    let inv : Profile := {convention := if variant = .main then .ordering else .main}
    let raw := Builder.emit p core
    verify "directory builder" (inspect p raw == some (Builder.frame p core))
    verify "opposite footer interpretation" ((inspect inv raw).isNone)
    verify "trailing padding" ((inspect p (raw ++ [0])).isNone)
    let sizeZero := core ++ [.directory (Builder.dir core),.footer ⟨0,Builder.ptr core⟩]
    let explicit := Frame.put (variant.encode true) sizeZero
    verify "size omitted" ((inspect p explicit).isSome)
    verify "trailing padding interpretation" ((inspect {p with paddingAfterFooter := true}
      (explicit ++ [0])).isSome && (inspect p (explicit ++ [0])).isNone)
    let badFoot (tail : Footer) :=
      Frame.put (variant.encode true) (core ++ [.directory (Builder.dir core),.footer tail])
    verify "wrong directory position" ((inspect p (badFoot ⟨0,Builder.ptr core+1⟩)).isNone)
    verify "wrong file size" ((inspect p (badFoot ⟨1,Builder.ptr core⟩)).isNone)
    let wrong (dir : Container.Directory) :=
      Frame.put (variant.encode true) (core ++ [.directory dir,.footer ⟨0,Builder.ptr core⟩])
    let dir := Builder.dir core
    verify "missing entry" ((inspect p (wrong {dir with entries := dir.entries.dropLast})).isNone)
    verify "wrong repeat pointer" ((inspect p (wrong {dir with repeated := 0})).isNone)
    let changed := dir.entries.modify 0 (fun e => {e with head := e.head ++ [0]})
    verify "wrong copied header" ((inspect p (wrong {dir with entries := changed})).isNone)
    for n in [0,1,95,96,97,98,99,100,101,102,103,104,105,124,125,126,127,128,16384] do
      let xs := List.replicate n 3
      let small := Store.compact p xs
      let complete := Store.complete p xs
      verify "compact inspect" (inspect p small == some (Store.compactFrame p xs))
      verify "extended inspect" (inspect p complete == some (Builder.frame p [Store.piece xs]))
      verify "convention mismatch" ((inspect inv small).isNone && (inspect inv complete).isNone)
  let a := data .whole []
  let b := data .first []
  let c := data .middle []
  let d := data .last []
  let z := metadata .metadata []
  let post := metadata .post []
  verify "compact multipart" ((inspect {} (Frame.put 0 [b,.padding 0,c,d])).isSome)
  for cases in [[],[a,a],[z,a],[c],[b],[d],[b,a,d],[b,b,d],[a,post],[a,.footer ⟨0,0⟩]] do
    verify "invalid compact" ((inspect {} (Frame.put 0 cases)).isNone)
  for cases in [[a],[z,a],[c],[b],[d],[b,b,d],[a,.footer ⟨0,0⟩,.footer ⟨0,0⟩],
      [z,z,a,.footer ⟨0,0⟩],[a,post,post,.footer ⟨0,0⟩],[z,metadata .global [],a,.footer ⟨0,0⟩],
      [post,a,.footer ⟨0,0⟩],[a,metadata (.repeated false) [],.footer ⟨0,0⟩]] do
    verify "invalid extended" ((inspect {} (Frame.put 4 cases)).isNone)
  verify "grammar alone insufficient" ((inspect {} (Frame.put 4 syntaxPieces)).isNone)
  let shortCase := Frame.signature ++ [4,0x84,0,2,0,0,7]
  let useHeader (h : Bytes) := shortCase ++ Chunk.put (.directory ⟨0,[⟨5,h⟩]⟩) ++
    Chunk.put (.footer ⟨0,11⟩)
  verify "nonminimal header retained" ((inspect {} (useHeader [0x84,0,2,0,0])).isSome)
  verify "normalized header mismatch" ((inspect {} (useHeader [4,2,0,0])).isNone)
  IO.println "Container ordering, exact directory and two footer conventions passed"

def fixedPoints : IO Unit := do
  let mut checked := 0
  let mut collisions := 0
  let mut lost := 0
  let boundaries := (List.range 10).flatMap fun i =>
    (List.range 40).map fun step => 128^i + step - 20
  for n in List.range 4096 ++ boundaries do
    if n < 2^63-9 then
      let sizes := ((List.range 9).map (n+·+1)).filter fun y => y == n + (Varint.put y).length
      verify "least sized footer" (sizes.min? == some (SelfSize.solve n))
      if sizes.length > 1 then collisions := collisions+1
    if 0 < n && n ≤ 2^63+8 then
      let widths := (List.range 10).filter fun w => 0 < w && w ≤ n && n-w < 128^w
      verify "minimal padding width" (widths.min? == some (Pad.widthFor n))
      let head := (Pad.chunk n).lengthField
      verify "padding varint" (Varint.field.all head == some (n-head.length))
      if head.length > (Varint.put (n-head.length)).length then lost := lost+1
      if n < 17000 then
        verify "exact padding" ((Pad.put n).length == n &&
          Chunk.parser.all (Pad.put n) == some (Pad.chunk n))
    checked := checked+1
  verify "padding gap" (Pad.widthFor 129 == 2 && Pad.payload 129 == 127)
  IO.println s!"checked {checked} footer/padding samples, {collisions} double roots, {lost} extended fields"

end Checks
