import RCompress.Formats.Zstd.Reverse.RepricedSet

open RCompress LZ Wave Zstd Backward

def main : IO Unit := do
  IO.println "case,n,width,parses,retained,values,after,joint,missing,after_bytes,joint_bytes"
  let runs : List Bytes := [4,5,6,7].flatMap fun i => [4,5,6,7].map fun j =>
    List.replicate i 0 ++ List.replicate j 1
  let examples := runs ++ [[0,2,1,2,0,2,1,2,2,1,2,2,2,2,2]]
  for (v,index) in examples.zipIdx do
    for w in [2,3,4,8] do
      let r := Joined.Request.full v 13 w
      let choices := Post.keep r
      let direct := choices.flatMap fun ts =>
        let n := (Direct.plan w (Shortcut.program 131071 ts)).length
        (assignments initial (asks 0 ts)).map fun (vs,_) => ((Search.serialize ts vs).length,n)
      let after := Post.frontierAfter r
      let joint := (Search.baseline.solve (Search.Wire.fresh r)).map Search.view
      unless direct == Post.offers r && Joint.Oracle.pareto direct == after &&
          after.all (fun z => joint.any fun x => x.1 ≤ z.1 && x.2 ≤ z.2) do
        throw <| IO.userError "after"
      let lost := joint.countP (fun p => !after.contains p)
      let best (xs : List (Nat × Nat)) := (xs.map Prod.fst).min?.getD 0
      IO.println s!"{index},{v.length},{w},{(Post.paths r).length},{choices.length},{direct.length},{after.length},{joint.length},{lost},{best after},{best joint}"
