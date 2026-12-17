import RCompress.Algorithms.Checkpoint.Variable.FailureClasses

namespace Experiments.NGRejectStudy

open RCompress RCompress.LZ RCompress.LZ.Checkpoint RCompress.LZ.Checkpoint.Variable

def run : IO Unit := do
  IO.println "distance,grant,short,long,statusClasses,atShort,atThreshold"
  let p := Limits.mk 32768 3 258
  for d in [1,2,3,4,7,16,17,64,256,512,4096,32768] do
    for k in [0,1,2,3,4,5,6,7,8] do
      let ts := [Token.copy d 3,Token.copy 1 4]
      let q := decideAll p k ts
      let below := q.reply (d-1)
      let enough := q.reply d
      let status := fun f => match f with
        | some Fault.invalid => "invalid"
        | some Fault.outputLimit => "limit"
        | none => "accepted"
      let empty := Checkpoint.stream p 0 [] k ts
      let full := Checkpoint.stream p 0 (List.replicate d 15) k ts
      unless response empty == below && response full == enough &&
          (below != enough) == decide (3 ≤ k) do throw <| IO.userError "failure boundary"
      IO.println s!"{d},{k},{d-1},{d},{if below == enough then 1 else 2},{status below},{status enough}"

end Experiments.NGRejectStudy
