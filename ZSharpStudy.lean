import RCompress.Formats.Zstd.Joint.EarliestLoss

open RCompress LZ Wave Zstd Zstd.Joined Stored Experiments.HeaderThreshold

namespace ZSharpStudy

def emit (root : System.FilePath) (name : String) (bytes : Bytes) : IO Unit := do
  unless Zstd.decode Zstd.http 39 bytes == some source do
    throw <| IO.userError "decode"
  IO.FS.writeBinFile (root / (name++".zst")) ⟨bytes.toArray⟩

def hex (xs : Bytes) : String :=
  let digits := "0123456789abcdef".toList.toArray
  String.ofList (xs.flatMap fun x =>
    [digits[x.toNat/16]?.getD '?',digits[x.toNat%16]?.getD '?'])

end ZSharpStudy

def main (args : List String) : IO Unit := do
  let root : System.FilePath := args.headD ".lake/joint-zstd-regret"
  IO.FS.createDirAll root
  let r := Gap.Witness.r
  let now := Wire.options Compact.boxes r
  let old := Gap.whole r r.solve
  let target := now.map (Wire.framed r)
  unless old == [(48,10)] && target == [(47,10)] do throw <| IO.userError "prices"
  IO.FS.writeBinFile (root / "source.bin") ⟨source.toArray⟩
  IO.println "name,variable_bits,issues,block,frame,hex"
  let candidates := [("fewer-bits",fewerBits),("fewer-bytes",fewerBytes),
    ("fewer-issues",Gap.Witness.fast)]
  for (name,ts) in candidates do
    let o := Wire.offer noTracks ts
    let b := (Group.choose noTracks source true o).1
    let out := plainHeader.bytes ++ b.bytes
    let issues := if b.kind == 2 then Direct.Period.cost 4 131071 ts
      else Direct.Immediate.issues 4 source
    ZSharpStudy.emit root name out
    IO.println s!"{name},{BitPath.score ts},{issues},{b.bytes.length},{out.length},{ZSharpStudy.hex out}"
  for a in now do
    let out := Wire.frame r a
    ZSharpStudy.emit root "joint" out
    IO.println s!"joint,,{(Wire.framed r a).2},{(Wire.block r a).bytes.length},{out.length},{ZSharpStudy.hex out}"
