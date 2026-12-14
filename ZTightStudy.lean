import RCompress.Cost.RatioNonempty

open RCompress Zstd Zstd.Compact
namespace ZTightStudy

def save (dir : System.FilePath) (name : String) (p : Seq.Count.Rule)
    (n : Nat) (bs : List Block) (cost result output : Nat) : IO Unit := do
  let msg := Ratio.zeros output
  let source := Ratio.input bs
  let some target := project p source | throw <| IO.userError "frame"
  unless decodeWith p http output source == some msg && decode http output target == some msg &&
      target == Ratio.input (bs.map (patch p)) && cost == source.length && result == target.length
      && project .firstByte target == some target do
    throw <| IO.userError "projection"
  let stem := s!"{name}-{n}"
  IO.FS.writeBinFile (dir / s!"{stem}.bin") ⟨msg.toArray⟩
  IO.FS.writeBinFile (dir / s!"{stem}-source.zst") ⟨source.toArray⟩
  IO.FS.writeBinFile (dir / s!"{stem}-target.zst") ⟨target.toArray⟩
  IO.println s!"{name},{n},{source.length},{target.length},{msg.length}"

end ZTightStudy

def main (args : List String) : IO Unit := do
  let [path] := args | throw <| IO.userError "output directory"
  IO.FS.createDirAll path
  IO.println "case,index,source,target,output"
  for n in [0,1,2,7,15,31,63,127,255,511,1023] do
    ZTightStudy.save path "first" .firstByte n (Ratio.standard n) (33+10*n) (27+7*n) (10+3*n)
    ZTightStudy.save path "silent" .numeric n (Ratio.numeric n) (14+8*n) (11+5*n) 0
    ZTightStudy.save path "four" .numeric n (Ratio.nonempty n) (18+8*n) (15+5*n) 4
