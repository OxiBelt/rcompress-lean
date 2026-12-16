import RCompress.Formats.Zstd.Reverse.ChoiceSearch

open RCompress LZ Wave Zstd Backward Backward.Search

def main : IO Unit := do
  IO.println "case,n,width,history,retained,peak,root,closed,fine,prices"
  let data : List Bytes := [[],List.replicate 7 0,List.replicate 9 1,
    (List.range 11).map (fun i => UInt8.ofNat (i%2)),
    (List.range 15).map (fun i => UInt8.ofNat (i%4))]
  for (v,id) in data.zipIdx do
    for w in [4,8] do
      for budget in [0,3,9] do
        let q : Search.Query := ⟨⟨v,13,3,w,budget⟩,Zstd.initial⟩
        let n := v.length
        let tab := Joint.build q.engine q.task.work.restricted w q.task.work.cap n
        let mut retained := 0
        let mut peak := 0
        for i in [:n+1] do
          let row := Joint.fetch n tab i
          retained := retained+row.length
          peak := max peak row.length
        let root := Joint.fetch n tab 0
        let closed := root.countP fun x => (q.engine.close x.code).isSome
        let fine := Search.baseline.fine q
        let small := Search.baseline.solve q
        unless small.length ≤ n+1 && !small.isEmpty && small.all (fun x =>
            x.run w q.task.work.cap [] == some v &&
            (payload x).length == (Search.view x).1) do throw <| IO.userError "result"
        IO.println s!"{id},{n},{w},{budget},{retained},{peak},{root.length},{closed},{fine.length},{small.length}"
