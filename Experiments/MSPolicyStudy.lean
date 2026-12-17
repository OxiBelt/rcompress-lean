import RCompress.Formats.Brotli.Snapshots.Order.SupportPolicy

namespace Experiments.MSPolicyStudy

open RCompress RCompress.Brotli RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.OrderDP

open RCompress.Brotli.Snapshots.OrderDP.Pages

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail.Prune

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail.Prune.Ranges

def run : IO Unit := do
  IO.println "positions,cap,cache,storage,direct,rolling,selected,calls,price"
  for n in [0,1,7,8,9,16,17,18,19,25,32,63,127,256,513,1024] do
    let xs := (List.range n).map fun i => (i/11+i%3)%7
    let old := Prune.sweep independent defaultPolicy 7 xs (Tail.periods n)
    let a := plainCost n
    let b := rollingCost n
    for cap in [0,b.storage-1,b.storage,64,8192].eraseDups do
      let c := Ranges.selected cap n
      let run := Ranges.adaptive defaultPolicy cap 7 xs
      let low := if b.storage ≤ cap then min a.traffic b.traffic else a.traffic
      unless run == old && c.storage ≤ cap && c.traffic == low do
        throw <| IO.userError "traffic choice"
      IO.println s!"{n},{cap},{useTable cap n},{c.storage},{a.traffic},{b.traffic},{c.traffic},{run.cost.calls},{run.best.bytes}"

end Experiments.MSPolicyStudy
