import RCompress.Formats.Zstd.ArchiveFront

open RCompress Zstd Retarget Archive

namespace ZAssembleStudy

def skip (tag : Nat) (bytes : Bytes) :=
  Wire.little 4 (0x184d2a50 + tag) ++ Wire.little 4 bytes.length ++ bytes

def forms : List (String × Select) :=
  [("preserve",fun h => preserve h.content),("optional",fun _ => anyForm),
   ("declare",fun _ => preserve (some 0)),("grid",fun h => noSegment (preserve h.content))]

def stored : Piece → Bytes
  | .skip xs => xs
  | .standard a => a.keep

def run (dir : System.FilePath) (name : String) (xs expected : Bytes) : IO Unit := do
  let goal : Goal := ⟨httpMax,none⟩
  let n := expected.length
  let some pieces := Archive.prepare http goal n xs | throw <| IO.userError "source"
  let old := pieces.map stored
  unless SplitReplay.decode http n xs == some expected do throw <| IO.userError "oracle"
  IO.FS.writeBinFile (dir / (name ++ ".bin")) ⟨expected.toArray⟩
  let mut index := 0
  for (label,allow) in forms do
    let selected := bills pieces allow
    unless !selected.isEmpty do throw <| IO.userError "empty menu"
    for pt in selected do
      let some (wire,b) := Archive.emit pieces allow pt.peak | throw <| IO.userError "missing point"
      let some after := Archive.prepare http goal n wire | throw <| IO.userError "broken frame"
      unless b == pt && b.bytes == wire.length && after.map stored == old do
        throw <| IO.userError "bill or suffix"
      for rule in [WindowRule.rfc,.inclusive] do
        unless SplitReplay.decode { http with rule } n wire == some expected do
          throw <| IO.userError s!"content {name} {label}"
      if pt.peak > 0 then
        if let some (_,lower) := Archive.emit pieces allow (pt.peak-1) then
          unless pt.bytes < lower.bytes do throw <| IO.userError "dominated"
      IO.FS.writeBinFile (dir / (name ++ "-" ++ toString index ++ ".zst")) ⟨wire.toArray⟩
      IO.println s!"{name},{index},{label},{xs.length},{n},{base pieces},{b.bytes},{b.peak},{selected.length}"
      index := index+1
    (← IO.getStdout).flush

def sample (n first : Nat) : Bytes :=
  let head : RawHeader := ⟨⟨0,false,false,false,1⟩,56,0,n-256⟩
  head.bytes ++ (Block.mk false 1 first [0]).bytes ++
    (Block.mk true 1 (n-first) [0]).bytes

def one (dir : System.FilePath) : IO Unit := do
  let payload := skip 15 [77,78,79]
  run dir "required" (sample 1025 1024 ++ payload ++ sample 1026 1024)
    (List.replicate 2051 0)
  run dir "optional" (payload ++ sample 1031 1025 ++ sample 1111 1110 ++ payload)
    (List.replicate 2142 0)
  run dir "metadata" (skip 3 [] ++ payload) []
  run dir "tiny" (encodePlain [1,2,3] ++ skip 2 [33] ++ encodePlain [7,7]) [1,2,3,7,7]

def corpus (dir : System.FilePath) (files : List String) : IO Unit := do
  let mut expected := ByteArray.empty
  for file in files do expected := expected ++ (← IO.FS.readBinFile file)
  for mode in ["1","3","9","19","group-priced-4096-16"] do
    let mut blocks := #[]
    for (file,i) in files.zipIdx do
      let wire := (← IO.FS.readBinFile (file ++ "." ++ mode ++ ".zst")).toList
      blocks := blocks ++ (skip (i%16) (wire.take 37)).toArray ++ wire.toArray
    run dir mode blocks.toList expected.toList

end ZAssembleStudy

def main (args : List String) : IO Unit := do
  let dir::files := args | throw <| IO.userError "output directory required"
  IO.FS.createDirAll dir
  IO.println "case,index,policy,input,output,retained,bytes,window,points"
  if files.isEmpty then return ← ZAssembleStudy.one dir
  ZAssembleStudy.corpus dir files
