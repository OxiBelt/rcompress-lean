import RCompress.Cost.BatchTotal

open RCompress LZ Wire Deflate Deflate.Dynamic Deflate.Describe

namespace DZProfileStudy
open RCompress.Deflate.Describe.Finite.All

def record (dir : System.FilePath) (name : String) (xs : Bytes) : IO Unit := do
  let ts := (Training.shortest 65536 16).tokens [] xs
  let b := Training.train ts
  let ws := Joint.input b
  let bs := batches ws
  let some result := Finite.All.emit b | throw <| IO.userError "arithmetic"
  let some old := Zeros.winner b | throw <| IO.userError "oracle"
  let requests := (List.range 8).foldl (fun n r => n+(asked bs r).length) 0
  let zeros := Joint.group bs 0
  let positiveWork := Joint.trials (positive bs)
  let standard := 64*positiveWork + requests*Joint.trials zeros
  let reduced := charges bs
  let suffix := low 15 4129
  let some (back,r) := readHeader .complete (result.bits++suffix) | throw <| IO.userError "parse"
  let raw := Describe.raw Finite.All.coder ts
  let wrapped := Gzip.wrap {} xs raw
  unless r == suffix && back.literals == b.literals && back.distances == b.distances &&
      result.info.fields == old.info.fields && result.length == old.length &&
      result.bits.length == result.length && reduced ≤ 1298496 &&
      Gzip.decode xs.length wrapped == some xs do throw <| IO.userError "header"
  IO.FS.writeBinFile (dir / (name++".gz")) ⟨wrapped.toArray⟩
  IO.FS.writeBinFile (dir / name) ⟨xs.toArray⟩
  IO.println s!"{name},{xs.length},{ws.length},{(positive bs).length},{zeros.length},{requests},{standard},{reduced},{result.length},{result.bits == old.bits},{raw.length}"
  (← IO.getStdout).flush

end DZProfileStudy

def main (args : List String) : IO Unit := do
  let dir : System.FilePath := args.headD ".lake/dzprofile"
  IO.FS.createDirAll dir
  IO.println "input,output,widths,positive,zero_runs,heads,dp_trials,arithmetic,header,same_bits,raw"
  if args.length ≤ 1 then
    for (name,xs) in [("empty",[]),("tiny",[1]),("flat",List.replicate 1024 5),
        ("all",(List.range 256).map UInt8.ofNat),
        ("lopsided",(List.range 97).flatMap fun i => List.replicate (i%11+1) (UInt8.ofNat i))] do
      DZProfileStudy.record dir name xs
  else
    for f in args.tail do
      let name := (System.FilePath.mk f).fileName.getD "file"
      DZProfileStudy.record dir name (← IO.FS.readBinFile f).toList
