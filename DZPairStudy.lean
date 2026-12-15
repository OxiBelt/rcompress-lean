import RCompress.Cost.PairSchedule

open RCompress LZ Wire Deflate Deflate.Dynamic Deflate.Describe

namespace DZPairStudy
open RCompress.Deflate.Describe.Finite.All

def batchWork (b : Batch) (r s d : Nat) :=
  let p := Joint.repeated r s 0 d
  let q := Joint.repeated r s 7 d
  Number.Cut.attempts p 0 false b.size +
    if Number.Cache.second r s d b.size then Number.Cut.attempts q 0 false b.size else 0

def record (dir : System.FilePath) (name : String) (xs : Bytes) : IO Unit := do
  let ts := (Training.shortest 65536 16).tokens [] xs
  let b := Training.train ts
  let ws := Joint.input b
  let bs := batches ws
  let result := Number.Cache.bits b
  let old := Finite.All.bits b
  let requests := (List.range 8).foldl (fun n r => n+(asked bs r).length) 0
  let zeros := Joint.group bs 0
  let cost := charges bs
  let asks := Number.Cache.requests bs
  let rows := Number.Cache.triples.foldl (fun acc (r,s,d) =>
    acc + zeros.foldl (fun total z => total + batchWork z r s d) 0) 0
  let evaluations := (positive bs).length*64 + rows
  let raw := Describe.raw Number.Cache.coder ts
  let ref := Describe.raw Finite.All.coder ts
  unless result == old && raw == ref && asks ≤ 81408 &&
      Gzip.decode xs.length (Gzip.wrap {} xs raw) == some xs do throw <| IO.userError "reuse"
  IO.FS.writeBinFile (dir / (name++".gz")) ⟨(Gzip.wrap {} xs raw).toArray⟩
  IO.FS.writeBinFile (dir / name) ⟨xs.toArray⟩
  IO.println s!"{name},{xs.length},{zeros.length},{requests*zeros.length},{asks},{asks-512*zeros.length},{cost},{evaluations},{result.length},{raw.length}"
  (← IO.getStdout).flush

end DZPairStudy

def main (args : List String) : IO Unit := do
  let dir : System.FilePath := args.headD ".lake/dzpair"
  IO.FS.createDirAll dir
  IO.println "input,bytes,zeros,reads,solves,second,original,paired,header,raw"
  if args.length ≤ 1 then
    for (name,xs) in [("empty",[]),("tiny",[1]),("flat",List.replicate 1024 5),
        ("all",(List.range 256).map UInt8.ofNat),
        ("lopsided",(List.range 97).flatMap fun i => List.replicate (i%11+1) (UInt8.ofNat i))] do
      DZPairStudy.record dir name xs
  else
    for f in args.tail do
      let name := (System.FilePath.mk f).fileName.getD "file"
      DZPairStudy.record dir name (← IO.FS.readBinFile f).toList
