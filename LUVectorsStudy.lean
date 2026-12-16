import RCompress.Formats.Brotli.Reference.WideVectors

open RCompress Brotli Brotli.Encode Brotli.Singleton

def savePair (dir : System.FilePath) (name : String) (xs ys : Bytes) : IO Unit := do
  IO.FS.writeBinFile (dir / (name++".bin")) ⟨xs.toArray⟩
  IO.FS.writeBinFile (dir / (name++".br")) ⟨ys.toArray⟩

def main (args : List String) : IO Unit := do
  let dir : System.FilePath := args.headD ".lake/static-refs"
  IO.FS.createDirAll dir
  let some s := Brotli.standard | throw <| IO.userError "standard"
  IO.println "length,id,distance,tag,output,old,new,price"
  for n in [4:25] do
    let count := population s.dict.words.depths n
    for id in (List.range 16) ++ [16,count-1,count*4+2,count*9+7] do
      let some out := s.dict.get n id | throw <| IO.userError "missing"
      let d := id+1
      let best := Singleton.choose d
      let v := Singleton.encode emptyFile n id out.length
      let old := Shared.One.emit out.length d n
      unless !out.isEmpty && Brotli.decompress s out.length v == some out &&
          Shared.decompress s false emptyFile.put out.length v == some out &&
          (Brotli.decompress s (out.length-1) v).isNone &&
          v.length ≤ old.length do throw <| IO.userError s!"ref {n} {id}"
      savePair dir s!"ref-{n}-{id}" out v
      IO.println s!"{n},{id},{d},{best.index.code},{out.length},{old.length},{v.length},{best.price}"
