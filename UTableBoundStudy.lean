import RCompress.Formats.Zstd.Reverse.OffsetTradeWitness
import RCompress.Formats.Zstd.Reverse.GroupedPlanner
import RCompress.Formats.Zstd.Reverse.DeferredRows

open RCompress LZ Wave Wave.Joint Zstd Backward Backward.Deferred

def main : IO Unit := do
  IO.println "case,n,width,cap,root,peak,total,offset_patterns,root_limit"
  for (v,id) in ([Floor.Ten.source,Post.Gap.source,List.replicate 9 0,
      (List.range 16).map fun i => UInt8.ofNat ((i*i+i/7)%2)] : List Bytes).zipIdx do
    let n := v.length
    for w in [3,8] do
      for d in [0,2,8,16] do
        let q := Search.Wire.fresh ⟨v,17,3,w,d⟩
        let g := (Deferred.machine q).tariff
        let tab := Grouped.table Route.combined 16 g q.task.work.restricted w d n
        let maximum (i : Nat) := Catalog.limit (Wave.Alphabet.single v) i (n-i) w d
        for i in [:n+1] do
          unless (Joint.fetch n tab i).length ≤ maximum i do throw <| IO.userError "row"
        let counts := tab.toList.map List.length
        let root := counts.getLast?.getD 0
        IO.println s!"{id},{n},{w},{d},{root},{counts.max?.getD 0},{counts.sum},{Catalog.count d},{maximum 0}"
