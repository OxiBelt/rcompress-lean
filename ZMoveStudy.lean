import RCompress.Formats.Zstd.MoveFrame
import RCompress.Formats.Zstd.NeedExamples
import RCompress.Formats.Zstd.GroupSection
import RCompress.Formats.Zstd.LiteralEncode

open RCompress Zstd Retarget

namespace ZMoveStudy

def goal : Goal := ⟨httpMax,none⟩

def process (dir : System.FilePath) (name : String) (input expected : Bytes)
    (dict : Option (Dictionary × Bytes) := none) : IO Unit := do
  let p : Policy := { maxWindow := 2^64, dictionary := fun _ => dict.map Prod.fst }
  let k := expected.length
  let some report := checked p goal k input | throw <| IO.userError s!"rejected {name}"
  let some fast := trusted p goal input | throw <| IO.userError "projection"
  unless report.request == fast.request && report.keep == fast.keep &&
      SplitReplay.decode p k input == some expected do
    throw <| IO.userError "validation"
  if k != 0 && (checked p goal (k-1) input).isSome then throw <| IO.userError "limit"
  IO.FS.writeBinFile (dir / (name ++ ".bin")) ⟨expected.toArray⟩
  if let some (_,bytes) := dict then IO.FS.writeBinFile (dir / (name ++ ".dict")) ⟨bytes.toArray⟩
  let old := report.original
  let was := input.length-report.keep.length
  let mut j := 0
  for (label,allow) in [("preserve",preserve old.content),("optional",anyForm),
      ("declare",preserve (some k))] do
    let heads := report.headers allow
    if heads.isEmpty then throw <| IO.userError "expected a feasible header"
    for r in heads do
      let wire := report.emit r
      for rule in [WindowRule.rfc,.inclusive] do
        unless SplitReplay.decode (goal.apply p rule) k wire == some expected do
          throw <| IO.userError s!"changed output {name} {label}"
      let some (h,tail) := readHeader wire | throw <| IO.userError "header"
      unless h == r.meaning && h.dictionary == old.dictionary && h.checksum == old.checksum &&
          h.window ≤ httpMax && tail == input.drop was && !r.desc.unused do
        throw <| IO.userError "changed body"
      if label == "preserve" && h.content != old.content then throw <| IO.userError "size"
      IO.FS.writeBinFile (dir / (name ++ "-" ++ toString j ++ ".zst")) ⟨wire.toArray⟩
      IO.println s!"{name},{j},{label},{input.length},{wire.length},{k},{was},{r.bytes.length},{old.window},{h.window},{r.desc.single},{h.content.isSome},{h.dictionary},{h.checksum}"
      j := j+1
  (← IO.getStdout).flush

def frame (h : RawHeader) (bs : List Block) (out : Bytes) :=
  h.bytes ++ bs.flatMap Block.bytes ++
    (if h.desc.checksum then Wire.little 4 (XXH.checksum out) else [])

def examples (dir : System.FilePath) : IO Unit := do
  let huge := { plainHeader with wd := 105 }
  let old : RawHeader := ⟨⟨3,true,false,false,3⟩,200,0,67⟩
  let out := List.replicate 67 43
  let run := frame old [⟨true,1,67,[43]⟩] out
  process dir "oversize" run out
  unless (checked http goal 67 run).isNone do throw <| IO.userError "source policy"
  let some tooSmall := checked { http with maxWindow := 2^64 } ⟨66,none⟩ 67 run
    | throw <| IO.userError "valid source"
  unless (tooSmall.headers anyForm).isEmpty do throw <| IO.userError "infeasible target"
  unless (trusted http goal (plainHeader.bytes ++ Projection.noBook.bytes)).isSome do
    throw <| IO.userError "lost blind spot"
  for bad in [run.dropLast,run ++ [3],run.set (run.length-1) ((run.getLast?.getD 0) ^^^ 1),
      plainHeader.bytes ++ Projection.noBook.bytes] do
    unless (checked { http with maxWindow := 2^64 } goal 67 bad).isNone do
      throw <| IO.userError "expected failure"
  process dir "empty" (frame huge [⟨true,0,0,[]⟩] []) []
  process dir "empty-rle" (frame huge [⟨true,1,0,[77]⟩] []) []
  for n in [256,4096,32768] do
    let pool := [65,66]
    let packed := Literals.store pool ++ Group.pack [⟨2,2*n+3,13⟩]
    let pre := List.replicate n 65 ++ List.replicate n 66
    let data := pre ++ pool ++ List.replicate 13 65
    let packet := frame huge [⟨false,1,n,[65]⟩,⟨false,1,n,[66]⟩,
      ⟨true,2,packed.length,packed⟩] data
    process dir s!"cross-{n}" packet data

def corpus (dir : System.FilePath) (file : String) : IO Unit := do
  let path := System.FilePath.mk file
  let name := path.fileName.getD file
  let base := path.parent.getD "."
  if name == "fixture.dict" then
    let raw := (← IO.FS.readBinFile path).toList
    let some d := readDictionary .rfc raw | throw <| IO.userError "dictionary"
    process dir "trained" (← IO.FS.readBinFile (base / "alice.dict.zst")).toList
      (← IO.FS.readBinFile (base / "alice29.txt.head")).toList (some (d,raw))
    let content := (← IO.FS.readBinFile (base / "grammar.lsp.head")).toList
    let some e := rawDictionary content | throw <| IO.userError "raw"
    process dir "raw" (← IO.FS.readBinFile (base / "grammar.raw.zst")).toList
      (← IO.FS.readBinFile (base / "grammar.lsp.bin")).toList (some (e,content))
  else
    let expected := (← IO.FS.readBinFile path).toList
    for mode in ["1","3","9","19","group-priced-4096-16"] do
      let data := (← IO.FS.readBinFile (file ++ "." ++ mode ++ ".zst")).toList
      process dir (name ++ "." ++ mode) data expected

end ZMoveStudy

def main (args : List String) : IO Unit := do
  let dir::files := args | throw <| IO.userError "output directory required"
  IO.FS.createDirAll dir
  IO.println "input,index,policy,old_bytes,bytes,output,old_header,header,old_window,window,segment,declared,dict,checksum"
  if files.isEmpty then return ← ZMoveStudy.examples dir
  for file in files do ZMoveStudy.corpus dir file
