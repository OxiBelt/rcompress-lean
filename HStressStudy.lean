import RCompress.Formats.Zstd.Reverse.GroupedStress

open RCompress LZ Wave Wave.Joint Zstd Backward Backward.Deferred

def main (args : List String) : IO Unit := do
  IO.println "n,case,cap,total,peak,root,root_minimum,all_minimum,offers,calls,ordinal_budget,limit"
  let endAt := if args.contains "--extended" then 28 else 24
  for n in [15,18,20,21,22,23,24,26,28] do
    if n > endAt then continue
    for (v,id) in ([(List.range n).map (fun i => UInt8.ofNat (i%4)),
        (List.range n).map (fun i => UInt8.ofNat ((i*i+i/7)%2))] : List Bytes).zipIdx do
      let q := Search.Wire.fresh ⟨v,17,3,8,16⟩
      let g := (Deferred.machine q).tariff
      let a := q.task.work.restricted
      let tab := Grouped.table Route.combined 0 g a 8 16 n
      let sizes := tab.toList.map List.length
      let mut totals : Route.Charges := ⟨0,0,0,0⟩
      for i in [:n] do
        let incoming := Joint.expand g a 8 16 i (Joint.fetch n tab)
        let charges := Route.account Route.combined incoming
        let saved := (Joint.fetch n tab i).length
        unless charges.floor == saved*(saved-1) do throw <| IO.userError "floor"
        totals := totals.add charges
      let root := sizes.getLast?.getD 0
      let stats := s!"{n},{id},16,{sizes.sum},{sizes.max?.getD 0},{root},{root*(root-1)}"
      IO.println s!"{stats},{totals.floor},{totals.n},{totals.full},{totals.restore},{totals.limit 1 1}"
      (← IO.getStdout).flush
