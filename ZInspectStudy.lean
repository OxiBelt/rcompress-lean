import RCompress.Cost.InspectLimit
import RCompress.Formats.Zstd.NeedExamples
import RCompress.Formats.Zstd.GroupSection
import RCompress.Formats.Zstd.LiteralEncode

open RCompress Zstd

namespace ZInspectStudy

def sealed (ok : Bool) : Bytes :=
  let data := [65,66,67] ++ List.replicate 23 (18 : UInt8)
  let h := { plainHeader with desc := { plainHeader.desc with checksum := true } }
  h.bytes ++ (Block.mk false 0 3 [65,66,67]).bytes ++ (Block.mk true 1 23 [18]).bytes ++
    Wire.little 4 (XXH.checksum data + if ok then 0 else 1)

def copy (d : Nat) : Bytes :=
  let data := Literals.store [65,66] ++ Group.pack [⟨2,d+3,37⟩]
  plainHeader.bytes ++ (Block.mk true 2 data.length data).bytes

def vectors : List (String × Bytes × Option Nat) :=
  [("empty",[],none),("skip",Expansion.emptySkip,some 0),
   ("raw",encodePlain [1,2,3],some 3),("rle",encodePlain (List.replicate 41 44),some 41),
   ("match",copy 2,some 39),("too-far",copy 3,none),
   ("no-book",plainHeader.bytes ++ Projection.noBook.bytes,none),
   ("checked",sealed true,some 26),("wrong-sum",sealed false,none),
   ("series",copy 2 ++ Expansion.emptySkip ++ sealed true,some 65),
   ("bad-next",sealed true ++ copy 3,none)]

def compare (name : String) (wire : Bytes) (expected : Option Nat) : IO Unit := do
  unless Inspect.size http 1000 wire == expected do
    throw <| IO.userError s!"reference {name}"
  let mut n := 0
  let mut accepted := 0
  for rule in [WindowRule.rfc,.inclusive] do
    for w in [1024,131072] do
      let p := { http with rule,maxWindow := w }
      for endPos in [:wire.length+1] do
        let cut := wire.take endPos
        for k in [0,2,3,25,26,38,39,40,41,64,65,1000] do
          let q := Inspect.size p k cut
          unless q == (SplitReplay.decode p k cut).map List.length do
            throw <| IO.userError s!"prefix {name} {endPos} {k}"
          n := n+1
          if q.isSome then accepted := accepted+1
  IO.println s!"{name},{wire.length},{n},{accepted},{expected.map toString |>.getD "reject"}"

def run : IO Unit := do
  IO.println "fixture,bytes,queries,accepted,output"
  for (name,wire,expected) in vectors do compare name wire expected
  for n in [8,9,10,11,12,13,19,134,1030,4102] do
    let source := Expansion.witness n
    let maximum := Expansion.maximum n
    unless Inspect.size http maximum source == some maximum &&
        (maximum == 0 || (Inspect.size http (maximum-1) source).isNone) do
      throw <| IO.userError "output cap"
    IO.println s!"sharp-{n},{n},{if maximum == 0 then 1 else 2},1,{maximum}"

def corpus (file : String) : IO Unit := do
  let bytes := (← IO.FS.readBinFile file).size
  let name := (System.FilePath.mk file).fileName.getD file
  for mode in ["1","3","9","19","group-priced-4096-16"] do
    let wire := (← IO.FS.readBinFile (file ++ "." ++ mode ++ ".zst")).toList
    let some (.standard h bs _,[]) := readFrame wire | throw <| IO.userError "frame"
    let some f := Inspect.scan noTracks 0 bs | throw <| IO.userError "analysis"
    let some y := Projection.scan noTracks 0 bs | throw <| IO.userError "geometry"
    unless f.count == bytes && y.count == bytes && y.need ==
        (Need.fixed (Projection.width bs)).join f.need &&
        Inspect.size http bytes wire == some bytes &&
        (Inspect.size http (bytes-1) wire).isNone do
      throw <| IO.userError "corpus"
    let header := { plainHeader with wd := 104 }
    let unchecked := header.bytes ++ bs.flatMap Block.bytes
    unless Inspect.size http bytes unchecked == some bytes &&
        (SplitReplay.decode http bytes unchecked).map List.length == some bytes do
      throw <| IO.userError "no checksum"
    IO.println s!"{name}.{mode},{bytes},{bs.length},{h.checksum},{unchecked.length},{f.need.rfc}"

end ZInspectStudy

def main (args : List String) : IO Unit := do
  if args.isEmpty then return ← ZInspectStudy.run
  IO.println "name,output,blocks,checksum,unchecked,semantic"
  for file in args do ZInspectStudy.corpus file
