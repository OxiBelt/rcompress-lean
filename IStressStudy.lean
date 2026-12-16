import RCompress.Formats.Zstd.Reverse.PriceStress

open RCompress LZ Wave Wave.Joint Zstd Backward Backward.Deferred

def main (args : List String) : IO Unit := do
  IO.println "n,case,old_proposals,new_proposals,old_retained,new_retained,old_peak,new_peak,old_tests,new_tests,old_scans,new_scans,limit_1_1_1,limit_10_8_1"
  let endAt := if args.contains "--extended" then 28 else 20
  for n in [8,10,12,15,18,20,22,24,26,28] do
    if n > endAt then continue
    for (v,id) in ([(List.range n).map (fun i => UInt8.ofNat (i%4)),
        (List.range n).map (fun i => UInt8.ofNat ((i*i+i/7)%2))] : List Bytes).zipIdx do
      let r : Joined.Request := ⟨v,17,3,8,16⟩
      let q := Search.Wire.fresh r
      let a := Reduce.profile (Deferred.machine q) Route.combined r
      let b := Reduce.profile (Reduce.machine q) (Reduce.groupedKey 16) r
      let low := Reduce.margin a b 1 1 1
      let high := Reduce.margin a b 10 8 1
      for (c,t,m) in [(1,1,low),(10,8,high)] do
        unless b.cost (c+m) t 1 ≥ a.cost c t 1 &&
            (m == 0 || b.cost (c+m-1) t 1 < a.cost c t 1) do throw <| IO.userError "budget"
      let sizes := s!"{n},{id},{a.proposals},{b.proposals},{a.retained},{b.retained},{a.peak},{b.peak}"
      IO.println s!"{sizes},{a.tests},{b.tests},{a.inspections},{b.inspections},{low},{high}"
      (← IO.getStdout).flush
