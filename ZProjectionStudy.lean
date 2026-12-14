import RCompress.Formats.Zstd.WireNeed
import RCompress.Formats.Zstd.RingDecode
import RCompress.Formats.Zstd.GroupSection
import RCompress.Formats.Zstd.LiteralEncode

open RCompress Zstd

namespace ZProjectionStudy

def bodyAt (d : Dictionary) (r : WindowRule) (w : Nat) (h : Header)
    (bs : List Block) (cs : Option Nat) (k : Nat) : Option Bytes := do
  if !bs.all (fun b => b.size ≤ blockLimit w && b.payload.length ≤ blockLimit w) then none
  else
    let p := { http with maxWindow := max w httpMax, rule := r, dictionary := fun _ => some d }
    SplitReplay.single p k (.standard { h with window := w } bs cs)

def run (name : String) (d : Dictionary) (wire known : Bytes) : IO Unit := do
  let some (.standard h bs cs,[]) := readFrame wire | throw <| IO.userError "single frame"
  let some x := Projection.scan d.tracks 0 bs | throw <| IO.userError "projection"
  let n := x.need
  let k := known.length
  unless bodyAt d .rfc h.window h bs cs k == some known && k == x.count do
    throw <| IO.userError s!"source mismatch {name}"
  let clipped := { d with content := LZ.retain n.seed d.content }
  for rule in [WindowRule.rfc,.inclusive] do
    let w := n.floor rule
    unless bodyAt clipped rule w h bs cs k == some known do
      throw <| IO.userError s!"miss {name} {w}"
    if 0 < w && (bodyAt d rule (w-1) h bs cs k).isSome then
      throw <| IO.userError s!"nonminimal {name} {w}"
  if n.seed > 0 then
    let smaller := { d with content := LZ.retain (n.seed-1) d.content }
    if (bodyAt smaller .rfc h.window h bs cs k).isSome then
      throw <| IO.userError "nonminimal seed"
  let mut lit := 0
  let mut skipped := 0
  let mut trees := 0
  let mut reused := 0
  let mut commands := 0
  for b in bs do
    if b.kind == 2 then
      let some (l,data) := Literals.readHeader b.payload | throw <| IO.userError "header"
      let some (q,_) := Seq.readAmount (data.drop l.packed) | throw <| IO.userError "count"
      commands := commands+q
      lit := lit+l.size
      skipped := skipped+l.packed
      if l.kind == 2 then trees := trees+1
      if l.kind == 3 then reused := reused+1
  IO.println s!"{name},{wire.length},{k},{bs.length},{h.window},{Projection.width bs},{n.rfc},{n.inclusive},{d.content.length},{n.seed},{commands},{lit},{skipped},{trees},{reused}"
  (← IO.getStdout).flush

def simple (bs : List Block) : Bytes :=
  plainHeader.bytes ++ (bs.flatMap Block.bytes)

def coded (qs : List Sequence) (pool : Bytes := []) : Block :=
  let data := Literals.store pool ++ Group.pack qs
  ⟨true,2,data.length,data⟩

def examples : IO Unit := do
  run "empty-RLE" emptyDictionary (simple [⟨true,1,0,[3]⟩]) []
  run "empty-raw" emptyDictionary (simple [⟨true,0,0,[]⟩]) []
  run "literal-only" emptyDictionary (simple [coded [] [88]]) [88]
  for n in [16,1000,4096] do
    let pre := [Block.mk false 1 n [97],Block.mk false 1 n [98]]
    let known := List.replicate n 97 ++ List.replicate n 98
    run s!"direct-{n}" emptyDictionary
      (simple (pre ++ [coded [⟨0,2*n+3,3⟩]])) (known ++ [97,97,97])
    let seed := List.replicate 27 42
    run s!"cross-{n}" ⟨0,seed,noTracks⟩
      (simple (pre ++ [coded [⟨0,2*n+4,3⟩]])) (known ++ [42,97,97])
  -- Treeless literals, one stream, regenerated and packed lengths
  -- zero, no preceding Huffman book. The two passes must disagree.
  let bad := Block.mk true 2 4 [3,0,0,0]
  unless (Projection.scan noTracks 0 [bad]).isSome &&
      (SplitReplay.decode http 1024 (simple [bad])).isNone do
    throw <| IO.userError "missing trust counterexample"

end ZProjectionStudy

open ZProjectionStudy

def main (args : List String) : IO Unit := do
  IO.println "name,wire,output,blocks,original,outer,rfc,inclusive,seed,required,commands,literals,packed,fresh,reuse"
  if args.isEmpty then examples
  for file in args do
    let path := System.FilePath.mk file
    let name := path.fileName.getD file
    let base := path.parent.getD "."
    if name == "fixture.dict" then
      let some d := readDictionary .rfc (← IO.FS.readBinFile path).toList
        | throw <| IO.userError "formatted dictionary"
      run "alice-dict" d (← IO.FS.readBinFile (base / "alice.dict.zst")).toList
        (← IO.FS.readBinFile (base / "alice29.txt.head")).toList
      let some raw := rawDictionary (← IO.FS.readBinFile (base / "grammar.lsp.head")).toList
        | throw <| IO.userError "raw dictionary"
      run "grammar-raw" raw (← IO.FS.readBinFile (base / "grammar.raw.zst")).toList
        (← IO.FS.readBinFile (base / "grammar.lsp.bin")).toList
    else
      let known := (← IO.FS.readBinFile path).toList
      for mode in ["1","3","9","19","group-priced-4096-16"] do
        let wire := (← IO.FS.readBinFile (file ++ "." ++ mode ++ ".zst")).toList
        run (name ++ "." ++ mode) emptyDictionary wire known
