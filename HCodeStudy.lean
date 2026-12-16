import RCompress.Formats.Zstd.Reverse.OffsetTradeWitness
import RCompress.Formats.Zstd.Reverse.GroupedCode

open RCompress LZ Wave Wave.Joint Zstd Backward Backward.Deferred

def main : IO Unit := do
  IO.println "case,n,mode,offered,retained,full_tests,ordinal_budget,buckets"
  let sources := [List.replicate 10 0,Floor.Ten.source,Post.Gap.source,
    (List.range 15).map (fun i => UInt8.ofNat (i%4)),
    (List.range 15).map (fun i => UInt8.ofNat ((i*i+i/7)%2))]
  for (v,id) in sources.zipIdx do
    let q := Search.Wire.fresh ⟨v,17,3,8,16⟩
    let a := q.task.work.restricted
    let g := (Deferred.machine q).tariff
    let tab := Joint.build g a 8 16 v.length
    for (key,index) in Route.modes.zipIdx do
      let part : (Joint.Row.order Deferred.State Unit).Key := Grouped.key key
      let mut candidates := 0
      let mut labels := 0
      let mut tests := 0
      let mut budget := 0
      let mut buckets := 0
      for i in [:v.length] do
        let xs := Joint.expand g a 8 16 i (Joint.fetch v.length tab)
        let result := part.select xs
        unless result == Joint.fetch v.length tab i do throw <| IO.userError "selection"
        let ledger := part.meter xs
        buckets := buckets+ledger.1.size
        candidates := candidates+xs.length
        labels := labels+result.length
        tests := tests+ledger.2
        budget := budget+part.tag.inspections xs.zipIdx
      IO.println s!"{id},{v.length},{index},{candidates},{labels},{tests},{budget},{buckets}"
