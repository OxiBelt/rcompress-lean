import RCompress.Formats.Brotli.Snapshots.Order.RowLength

namespace Experiments.MSHoistStudy

open RCompress RCompress.Brotli RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.OrderDP

open RCompress.Brotli.Snapshots.OrderDP.Pages

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail.Prune

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail.Prune.Ranges

def run : IO Unit := do
  IO.println "labels,rows,trials,filtered,charged,visits,width,logicalListScansSaved"
  for k in [1,3,5,7,9] do
    for n in [0,1,8,17,18,33,128,257,1024] do
      let xs := (List.range n).map fun i => (i/7+(i*i+3*i)%5)%k
      let ref := Ranges.complete defaultPolicy k xs
      let next := Ranges.finish defaultPolicy k xs n
      unless ref.state == next.state && ref.table.width == next.table.width &&
          ref.table.masks == next.table.masks && ref.doubles == next.doubles do
        throw <| IO.userError "length hoist"
      let m := next.state.cost
      IO.println s!"{k},{n},{m.trials},{m.rejected},{m.solved},{m.visits},{next.table.width},{2*m.trials}"

end Experiments.MSHoistStudy
