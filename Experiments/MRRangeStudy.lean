import RCompress.Formats.Brotli.Snapshots.Order.GroupInterval

namespace Experiments.MRRangeStudy

open RCompress RCompress.Brotli RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.OrderDP

open RCompress.Brotli.Snapshots.OrderDP.Pages

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail.Prune

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail.Prune.Ranges

def run : IO Unit := do
  IO.println "length,groups,tests,empty,partial,maximum"
  for n in [0,1,2,7,8,9,15,16,17,31,67,129,260,513] do
    let xs := (List.range n).map fun i => (i*i+43*i+7*(i/31))%16
    let mut tests := 0
    let mut emptyCount := 0
    let mut cut := 0
    let mut high := 0
    for j in [:Ranges.groups xs+3] do
      for w in [:19] do
        let v := Ranges.span xs j w
        let expected := key ((xs.toArray.extract (j*8) ((j+w)*8)).toList)
        let next := Ranges.span xs (j+w) w
        unless v == expected && (v ||| next) == Ranges.span xs j (2*w) && v < 65536 do
          throw <| IO.userError "group range"
        if v == 0 then emptyCount := emptyCount+1
        if j*8 < n && n < (j+w)*8 then cut := cut+1
        tests := tests+1
        high := max high v
    IO.println s!"{n},{Ranges.groups xs},{tests},{emptyCount},{cut},{high}"

end Experiments.MRRangeStudy
