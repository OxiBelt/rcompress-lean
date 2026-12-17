import RCompress.Algorithms.Checkpoint.Variable.SuccessCapacity

namespace Experiments.NGLowerStudy

open RCompress RCompress.LZ RCompress.LZ.Checkpoint RCompress.LZ.Checkpoint.Variable

def run : IO Unit := do
  IO.println "seed,reach,states,smallestSource,largestSource,moduloCollision"
  let p := Limits.mk 32 1 32
  for s in [0,1,2,4,8,16,32] do
    let ts := if s == 0 then [] else [Token.copy s 1]
    for r in [0,1,2,3,4,7,8,16,32] do
      let states := Variable.capacity r ts
      let a := Variable.source r ts 0
      let b := Variable.source r ts (states-1)
      let same := Variable.label r ts a % (states-1) == Variable.label r ts b % (states-1)
      let different := observe p r a ts != observe p r b ts
      unless same && different == decide (1 < states) do throw <| IO.userError "lost state"
      IO.println s!"{s},{r},{states},{a.length},{b.length},{same && different}"

end Experiments.NGLowerStudy
