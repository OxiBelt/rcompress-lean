import RCompress.Experiments.RisingSeries

open RCompress Zstd Retarget Archive

namespace ZRiseStudy

def run (dir : System.FilePath) (n : Nat) : IO Unit := do
  let source := Rising.input n
  let k := 1025*n+n*(n-1)/2
  let some jobs := Archive.prepare http Rising.goal k source
    | throw <| IO.userError "source"
  unless jobs.length == n && (Archive.prepare http Rising.goal (k-1) source).isNone do
    throw <| IO.userError "budget"
  let bills := curve jobs Rising.disclose
  unless bills.length == n+1 do throw <| IO.userError "frontier"
  let anchor := base jobs+7*n
  for (b,i) in bills.zipIdx do
    unless b.bytes == anchor+i && b.peak+i == 1024+n do throw <| IO.userError "curve"
  let mut samples := 0
  if n ≤ 64 then
    let zeros := ByteArray.mk (Array.replicate k 0)
    IO.FS.writeBinFile (dir / s!"{n}.bin") zeros
    for (b,i) in bills.zipIdx do
      let some (wire,point) := Archive.emit jobs Rising.disclose b.peak
        | throw <| IO.userError "emit"
      unless b == point && wire.length == b.bytes &&
          SplitReplay.decode http k wire == some zeros.toList do
        throw <| IO.userError "output"
      IO.FS.writeBinFile (dir / s!"{n}-{i}.zst") ⟨wire.toArray⟩
      samples := samples+1
  IO.println s!"{n},{k},{source.length},{base jobs},{bills.length},{anchor},{anchor+n},{samples}"

end ZRiseStudy

def main (args : List String) : IO Unit := do
  let [dir] := args | throw <| IO.userError "output directory"
  IO.FS.createDirAll dir
  IO.println "frames,output,original,body,points,cheap_bytes,floor_bytes,emitted"
  for n in [1,2,4,8,16,32,64,256,1024,2048,4096] do ZRiseStudy.run dir n
