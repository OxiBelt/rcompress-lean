import RCompress.Formats.Zstd.Reverse.ChoiceOracle

open RCompress LZ Wave Zstd Backward Backward.Search

def main : IO Unit := do
  IO.println "length,width,init,sources,assignments,products,distinct,efficient"
  for n in [:8] do
    for w in [2,4,8] do
      for (r,id) in [Zstd.initial,⟨2,2,1⟩,⟨1,1,1⟩].zipIdx do
        let mut spells := 0
        let mut products := 0
        let mut unique := 0
        let mut front := 0
        for i in [:2^n] do
          let v := (List.range n).map (fun j => UInt8.ofNat (i/2^j%2))
          let q : Search.Query := ⟨Joined.Request.full v 11 w,r⟩
          let all := Search.Product.raw q
          let mut size := 0
          for ts in LZ.enumerate Group.limits [] v do
            let count := (assignments r (asks 0 ts)).length
            spells := spells+count
            size := size+count*(Rebase.routes 131071 ts [Direct.mode w]).length
          let reference := Joint.Oracle.pareto all
          let solver := (chosen (q.task.work.solve q.engine)).map Search.view
          unless all.length == size && solver.length == reference.length &&
              reference.all solver.contains do throw <| IO.userError "oracle"
          products := products + all.length
          unique := unique + all.eraseDups.length
          front := front + reference.length
        IO.println s!"{n},{w},{id},{2^n},{spells},{products},{unique},{front}"
