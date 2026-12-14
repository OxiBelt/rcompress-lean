import RCompress.Formats.Shared.WriteGroup
import RCompress.Formats.Shared.Split

open RCompress Wire Brotli Retention Shared

namespace BFilesStudy

def check (s : Standard) (dir : System.FilePath) (name : String) (seed : Bytes)
    (data : List (Bytes × Bytes)) (negative : Bool) : IO Unit := do
  let dictionary : Shared.File := ⟨seed,{}⟩
  let dict := dictionary.put
  let inputs := data.map fun x => Group.Input.mk x.1 x.2.length
  let expect := data.map Prod.snd
  let some batch := Group.plan s false dict inputs | throw <| IO.userError s!"source {name}"
  unless batch.records.map Group.Record.decoded == expect do throw <| IO.userError "contents"
  let plain := batch.front .concurrent
  let peak := batch.front .sequential
  unless !peak.isEmpty && peak.all plain.contains do throw <| IO.userError "menus"
  if negative then
    unless (Group.plan s false dict.dropLast inputs).isNone &&
        (Group.plan s false dict (inputs ++ [⟨[],0⟩])).isNone &&
        (Group.rewrite s false dict inputs .concurrent 32 (seed.length+1)).isNone do
      throw <| IO.userError "refusal"
  for c in plain do
    let some output := batch.emit dict 16 c | throw <| IO.userError "emit"
    let some trimmed := Shared.File.read false output.dictionary | throw <| IO.userError "file"
    unless trimmed == dictionary.trim (seed.length-c) &&
        output.files.map Group.Input.limit == inputs.map Group.Input.limit &&
        output.files.map (Group.evaluate s false output.dictionary) == expect.map some do
      throw <| IO.userError "paired"
    if negative then
      unless Group.rewrite s false dict inputs .concurrent 3 c == some output &&
          Group.rewrite s false dict inputs .sequential 5 c ==
            (if peak.contains c then some output else none) do throw <| IO.userError "policies"
    let base := s!"{name}-{c}"
    IO.FS.writeBinFile (dir / (base ++ ".raw")) ⟨trimmed.lz.toArray⟩
    for (dst,want) in output.files.zip expect, idx in [0:output.files.length] do
      let file := s!"{base}-{idx}"
      IO.FS.writeBinFile (dir / (file ++ ".br")) ⟨dst.bytes.toArray⟩
      IO.FS.writeBinFile (dir / (file ++ ".bin")) ⟨want.toArray⟩
    let old := (inputs.map fun x => x.bytes.length).sum
    let new := (output.files.map fun x => x.bytes.length).sum
    let sum := Common.price batch.clients .concurrent c
    let high := Common.price batch.clients .sequential c
    IO.println s!"{name},{inputs.length},{seed.length},{c},{trimmed.lz.length},{sum},{high},{peak.contains c},{old},{new}"
    (← IO.getStdout).flush

def bytes (n : Nat) := (List.range n).map Nat.toUInt8

def word (d i slack : Nat) :=
  let w := Window.mk i false
  let literals := List.replicate (w.size+slack) (65 : UInt8)
  let raw := rawBlock w.wire.length literals
  (pack (w.wire ++ raw ++ Split.single true (w.size+d+1) 4),literals ++ "time".toUTF8.toList)

def localMatch : Bytes × Bytes :=
  let w := Window.mk 13 false
  let literals := List.replicate 5000 (65 : UInt8)
  let raw := rawBlock w.wire.length literals
  (pack (w.wire ++ raw ++ Split.single true 5000 4),List.replicate 5004 65)

def cases (s : Standard) (dir : System.FilePath) : IO Unit := do
  check s dir "empty" (bytes 20) [] true
  check s dir "overlap" (bytes 2048) [word 2048 10 2048,word 2048 11 2048] true
  check s dir "different" (bytes 3072) [word 3072 10 3073,word 3072 11 3073] true
  check s dir "concurrent" (bytes 4096) [localMatch,word 4096 10 4096] true
  let tail (k : Nat) := (One.emit k k k,(bytes 256).drop (256-k))
  check s dir "repeat" (bytes 256) [tail 4,tail 129,tail 4] true

end BFilesStudy

def main (args : List String) : IO Unit := do
  let dir::files := args | throw <| IO.userError "output directory"
  let some s := Brotli.standard | throw <| IO.userError "standard"
  IO.FS.createDirAll dir
  IO.println "group,clients,dictionary,cut,suffix,concurrent,peak,peak_efficient,old_wires,wires"
  if files.isEmpty then return ← BFilesStudy.cases s dir
  let seed := (← IO.FS.readBinFile ".research-cache/clip-in/base.raw").toList
  let mut full := #[]
  let mut short := #[]
  for file in files do
    let expected := (← IO.FS.readBinFile file).toList
    let name := (System.FilePath.mk file).fileName.getD file
    for q in ["6","11"] do
      let key := name ++ "." ++ q
      let wire := (← IO.FS.readBinFile (".research-cache/clip-in/" ++ key ++ ".br")).toList
      full := full.push (wire,expected)
      if name == "ptt5.bin" || key == "kennedy.xls.bin.6" then short := short.push (wire,expected)
  BFilesStudy.check s dir "all" seed full.toList false
  BFilesStudy.check s dir "no-words" seed short.toList false
