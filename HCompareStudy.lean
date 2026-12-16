import RCompress.Formats.Zstd.Reverse.GroupedStudy

open RCompress LZ Wave Wave.Joint Zstd Backward Backward.Deferred

def main : IO Unit := do
  IO.println "n,case,mode,inputs,base_floor,calls,ordinal_budget,limit_1_1,limit_8_1"
  for n in [8,12,15,18,20] do
    for (v,id) in ([(List.range n).map (fun i => UInt8.ofNat (i%4)),
        (List.range n).map (fun i => UInt8.ofNat ((i*i+i/7)%2))] : List Bytes).zipIdx do
      let q := Search.Wire.fresh ⟨v,17,3,8,16⟩
      let g := (Deferred.machine q).tariff
      let tab := Grouped.table Route.combined 16 g q.task.work.restricted 8 16 n
      let xs := Joint.expand g q.task.work.restricted 8 16 0 (Joint.fetch n tab)
      for (h,mode) in [Route.baseKey,Route.entries,Route.sample,Route.combined].zipIdx do
        let z := Route.account h xs
        for test in [1,8] do
          let bound := z.limit test 1
          unless z.estimated test 1 bound ≥ test*z.floor &&
              (bound == 0 || z.estimated test 1 (bound-1) < test*z.floor) do
            throw <| IO.userError "threshold"
        IO.println s!"{n},{id},{mode+1},{z.n},{z.floor},{z.full},{z.restore},{z.limit 1 1},{z.limit 8 1}"
