import RCompress.Algorithms.Checkpoint.PositionCap

namespace Experiments.NFCountStudy

open RCompress RCompress.LZ RCompress.LZ.Checkpoint

def run : IO Unit := do
  IO.println "window,reach,output,visits,distinct,residual,keys,bound,attains"
  for w in [1,2,4,7,16,32,64,128,256] do
    for m in ([1,w/2,w,w+1,2*w] : List Nat).eraseDups do
      for r in ([0,1,w/2,w-1,w] : List Nat).eraseDups do
        let ts := if m == 0 then [] else [Token.copy w m]
        let raw := visits 0 ts
        let old := Credit.indices ts
        let keys := addresses w r ts
        let bound := min w (max r m)
        unless raw.length ≤ m && old.length ≤ raw.length && keys.length == bound do
          throw <| IO.userError "sharp volume"
        IO.println s!"{w},{r},{m},{raw.length},{old.length},{live w r ts},{keys.length},{bound},{keys.length == bound}"

end Experiments.NFCountStudy
