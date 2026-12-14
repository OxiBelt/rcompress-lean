import RCompress.Formats.Shared.TrimAvailable
import RCompress.Formats.Shared.Split

open RCompress Wire Brotli Retention
namespace BChangeStudy

def trial (s : Standard) (dir : System.FilePath) (name : String) (seed xs expected : Bytes)
    (checkCuts : Bool) : IO Unit := do
  let f : Shared.File := ⟨seed,{}⟩
  let dict := f.put
  let n := expected.length
  let some q := Shared.Selection.plan s false n dict xs | throw <| IO.userError s!"source {name}"
  unless q.decoded == expected && !q.menu.isEmpty do throw <| IO.userError "input"
  if checkCuts then
    unless (Shared.Selection.choose s false n dict xs 7 9 0).isNone &&
        (Shared.Selection.plan s false n dict.dropLast xs).isNone &&
        (Shared.Selection.plan s false n dict xs.dropLast).isNone &&
        (Shared.Selection.plan s false (n-1) dict xs).isNone do
      throw <| IO.userError "negative"
  IO.FS.writeBinFile (dir / (name ++ ".bin")) ⟨expected.toArray⟩
  for (bits,k) in q.menu do
    let win := q.window bits
    let some pair := q.write dict xs 16 bits k | throw <| IO.userError "edit"
    let some new := Shared.File.read false pair.dictionary | throw <| IO.userError "dictionary"
    unless new == f.trim k && new.lz.length == k &&
        Shared.decompress s false pair.dictionary n pair.stream == some expected &&
        pair.dictionary.length+(seed.length-k) ≤ dict.length &&
        pair.stream.length == q.report.price xs win do throw <| IO.userError "rewrite"
    if checkCuts then
      for lanes in [0,1,7,32] do
        unless Shared.Selection.choose s false n dict xs lanes bits k == some pair do
          throw <| IO.userError "lanes"
    let id := s!"{name}-{bits}"
    IO.FS.writeBinFile (dir / (id ++ ".raw")) ⟨new.lz.toArray⟩
    IO.FS.writeBinFile (dir / (id ++ ".dict")) ⟨pair.dictionary.toArray⟩
    IO.FS.writeBinFile (dir / (id ++ ".br")) ⟨pair.stream.toArray⟩
    IO.println s!"{name},{q.menu.length},{q.report.source.bits},{bits},{seed.length},{k},{dict.length},{pair.dictionary.length},{xs.length},{pair.stream.length},{n}"
    (← IO.getStdout).flush

def exchange (s : Standard) (dir : System.FilePath) (position dict : Nat) (two : Bool) : IO Unit := do
  let old := Window.mk 10 false
  let seed := (List.range dict).map fun i => (128+i%127).toUInt8
  let literals := List.replicate position (65 : UInt8)
  let prefixData := rawBlock old.wire.length literals
  let d := old.size + dict + 1
  let first := Shared.Split.single (!two) d 4
  let last := if two then Shared.Split.single true d 4 else []
  let xs := pack (old.wire ++ prefixData ++ first ++ last)
  let words := if two then "timetime" else "time"
  trial s dir s!"shift-{position}-{dict}-{two}" seed xs (literals ++ words.toUTF8.toList) true

def synthetic (s : Standard) (dir : System.FilePath) : IO Unit := do
  for (n,d) in [(1800,1000),(2032,1024),(5000,4096),(5500,4096)] do
    for twice in [false,true] do
      exchange s dir n d twice
  for k in [4,127,128,129] do
    let seed := (List.range 145).map Nat.toUInt8
    trial s dir s!"tail-{k}" seed (Shared.One.emit k k k) (seed.drop (145-k)) true

end BChangeStudy

def main (args : List String) : IO Unit := do
  let dir::files := args | throw <| IO.userError "output directory"
  let some std := Brotli.standard | throw <| IO.userError "standard"
  IO.FS.createDirAll dir
  IO.println "input,choices,old_bits,bits,old_seed,seed,old_dict,dict,old_wire,wire,output"
  if files.isEmpty then return ← BChangeStudy.synthetic std dir
  let src := (← IO.FS.readBinFile ".research-cache/clip-in/base.raw").toList
  for file in files do
    let expected := (← IO.FS.readBinFile file).toList
    let name := (System.FilePath.mk file).fileName.getD file
    for q in ["6","11"] do
      let key := name ++ "." ++ q
      let bytes := (← IO.FS.readBinFile (".research-cache/clip-in/" ++ key ++ ".br")).toList
      BChangeStudy.trial std dir key src bytes expected false
