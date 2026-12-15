import RCompress.Formats.Deflate.SparseDepth

open RCompress Deflate Deflate.Describe Deflate.Describe.Pulse JointKey.Bucket

def main (args : List String) : IO Unit := do
  let dir : System.FilePath := args.headD ".lake/dtight"
  IO.FS.createDirAll dir
  let b := WireCase.witness
  let some h := Dynamic.write .complete b | throw <| IO.userError "write"
  let gz := WireCase.file h
  let bs := batches (Joint.input b)
  unless Gzip.decode 4 gz == some [1,1,1,1] && (Gzip.decode 3 gz).isNone &&
      (schedule bs).length == 140 && sparsePrice 61 52 bs == densePrice 61 bs do
    throw <| IO.userError "member"
  IO.FS.writeBinFile (dir / "limit.gz") ⟨gz.toArray⟩
  IO.FS.writeBinFile (dir / "limit.bin") ⟨#[1,1,1,1]⟩
  IO.println "target,budget,zero_classes,paths,witness,header_bits,gzip_bytes"
  for target in [70,71] do
    for n in [316,318] do
      for z in [5:11] do
        let rows := Explore.pool target n z
        let selected := rows.findIdx? (fun row => Explore.matchesBook row b)
        if target == 70 && n == 316 && z == 7 && selected != some 0 then
          throw <| IO.userError "discovery"
        let showWire := selected.isSome
        IO.println s!"{target},{n},{z},{rows.length},{selected.isSome},{if showWire then h.length else 0},{if showWire then gz.length else 0}"
