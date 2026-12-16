import RCompress.Formats.Brotli.Reference.ActualFiles

open RCompress Brotli Brotli.Encode Brotli.Singleton Shared Brotli.Singleton.Boundary

open Boundary.Example

def save (root : System.FilePath) (name : String) (raw : Bytes) :=
  IO.FS.writeBinFile (root / name) ⟨raw.toArray⟩

def main (args : List String) : IO Unit := do
  let root : System.FilePath := args.headD ".lake/required"
  IO.FS.createDirAll root
  let some s := Brotli.standard | throw <| IO.userError "standard"
  IO.println "fixture,dictionary,payload,bytes,shortRejected,decimal"
  for cut in [false,true] do
    let f := Example.data cut
    let raw := f.put
    let cases := if cut then [("unique",late true,wanted)]
      else [("alias",late false,special),("earlier",early,special)]
    for (name,compressed,out) in cases do
      let enough := Shared.decompress s true raw out.length compressed
      let short := Shared.decompress s false raw (out.length-1) compressed
      unless enough == some out && short.isNone do throw <| IO.userError "output"
      save root (name++".dict") raw
      save root (name++".br") compressed
      save root (name++".bin") out
      let text := String.intercalate "-" (compressed.map fun b => toString b.toNat)
      IO.println s!"{name},{raw.length},{compressed.length},{out.length},{short.isNone},{text}"
