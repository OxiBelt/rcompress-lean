import RCompress.Experiments.BatchPeak

open RCompress LZ Wire Deflate Deflate.Dynamic Deflate.Describe

namespace DZFullStudy

def verify (b : Books) (fs : List Nat) : IO Nat := do
  let got := Finite.describe .complete b fs
  let cost := Finite.estimate .complete b fs
  let old := prepare .complete b fs
  unless got.map Proposal.length == cost && old.map Proposal.length == cost do
    throw <| IO.userError "price"
  let some p := got | return 0
  let suffix := low 8 207
  let some (back,rest) := readHeader .complete (p.bits++suffix) | throw <| IO.userError "header"
  let tried := Finite.queries (prices p.info) (b.literals++b.distances)
  unless rest == suffix && p.bits.length == p.length && tried ≤ 1113 &&
      back.literals == b.literals && back.distances == b.distances do
    throw <| IO.userError "wrong table"
  return tried

def key (dir : System.FilePath) (name : String) (xs : Bytes) : IO Unit := do
  let ts := (Training.shortest 65536 16).tokens [] xs
  let b := Training.train ts
  let input := b.literals++b.distances
  let runCount := (batches input).length
  let mut probes := 0
  for fs in menu do probes := probes + (← verify b fs)
  let chosen := Finite.bits b
  let cut := standard.encode b
  let stream := Describe.raw Finite.coder ts
  let framed := Gzip.wrap {} xs stream
  unless chosen.length == cut.length && stream.length == (Describe.raw standard ts).length &&
      Gzip.decode xs.length framed == some xs do throw <| IO.userError "decode"
  IO.FS.writeBinFile (dir / (name++".gz")) ⟨framed.toArray⟩
  IO.FS.writeBinFile (dir / name) ⟨xs.toArray⟩
  IO.println s!"{name},{xs.length},{ts.length},{input.length},{runCount},{3*Describe.work input},{probes},{chosen.length},{chosen == cut},{stream.length}"

end DZFullStudy

def main (args : List String) : IO Unit := do
  let dir : System.FilePath := args.headD ".lake/dzfull"
  IO.FS.createDirAll dir
  let peak ← DZFullStudy.verify Finite.Test.exampleBook Finite.Test.exampleMeta.fields
  unless peak == 1113 do throw <| IO.userError "extreme"
  IO.println "input,bytes,tokens,widths,runs,dp_trials,formula_trials,header,same_bits,raw"
  if args.length ≤ 1 then
    for (name,xs) in [("empty",[]),("tiny",[1]),("flat",List.replicate 1024 5),
        ("all",(List.range 256).map UInt8.ofNat),
        ("lopsided",(List.range 97).flatMap fun i => List.replicate (i%11+1) (UInt8.ofNat i))] do
      DZFullStudy.key dir name xs
  else
    for f in args.tail do
      let name := (System.FilePath.mk f).fileName.getD "file"
      DZFullStudy.key dir name (← IO.FS.readBinFile f).toList
