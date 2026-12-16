import RCompress.Formats.Zstd.Reverse.ChoiceSize

open RCompress LZ Wave Zstd Backward Backward.Search

def main : IO Unit := do
  IO.println "case,n,width,initial,spellings,prices,minimum,least_issues"
  let cases : List Bytes := [[],[1],[1,2,1,2,1,2],List.replicate 7 1,
    (List.range 12).map (fun i => UInt8.ofNat (i%4)),
    [0,0,0,0,1,0,0,0,0]]
  for (v,id) in cases.zipIdx do
    for w in [2,4,8] do
      for (start,idx) in [Zstd.initial,⟨1,1,1⟩,⟨3,4,1⟩].zipIdx do
        let q : Search.Query := ⟨Joined.Request.full v 17 w,start⟩
        let rows := Search.chosen (q.task.work.solve q.engine)
        let expected := (LZ.enumerate Group.limits [] v).flatMap fun ts =>
          let waves := Direct.plan w (Shortcut.program q.task.work.cap ts)
          (Zstd.assignments start (asks 0 ts)).map fun (vs,_) =>
            ((Search.serialize ts vs).length,waves.length)
        let ref := Joint.Oracle.pareto expected
        let costs := rows.map Search.view
        unless costs.length == ref.length && ref.all costs.contains do
          throw <| IO.userError "rounding"
        let lo := (costs.map Prod.fst).min?.getD 0
        let fast := (costs.map Prod.snd).min?.getD 0
        IO.println s!"{id},{v.length},{w},{idx},{expected.length},{costs.length},{lo},{fast}"
