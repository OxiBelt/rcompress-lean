import RCompress.Formats.Zstd.Reverse.OffsetTradeWitness
import RCompress.Formats.Zstd.Reverse.MergeAmbiguity
import RCompress.Formats.Zstd.Reverse.DeferredReduction

open RCompress LZ Wave Zstd Backward

def main : IO Unit := do
  IO.println "case,n,width,depth,fine,projected,exhaustive,assignments"
  let sources := [[],List.replicate 9 0,Floor.Ten.source,Post.Gap.source,Fuse.Tie.source,
    (List.range 14).map (fun i => UInt8.ofNat (i%4))]
  for (v,id) in sources.zipIdx do
    for w in [3,8] do
      for depth in [1,8] do
        let q := Search.Wire.fresh ⟨v,11,depth,w,8⟩
        let paths := Fuse.admissible q
        let all := paths.map (Fuse.fee q)
        let oracle := Joint.Oracle.pareto all
        let raw := Deferred.solve q
        let picked := (Deferred.chosen q).map Deferred.view
        unless picked.length == oracle.length && picked.all oracle.contains &&
            oracle.all picked.contains do throw <| IO.userError "projection"
        let options := paths.foldl
          (fun n ts => n+(assignments q.start (asks 0 ts)).length) 0
        IO.println s!"{id},{v.length},{w},{depth},{raw.length},{picked.length},{paths.length},{options}"
