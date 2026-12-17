import RCompress.Formats.Brotli.Snapshots.Order.MaskSearch

namespace Experiments.MTLoopStudy

open RCompress RCompress.Brotli RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.OrderDP

open RCompress.Brotli.Snapshots.OrderDP.Pages

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail.Prune

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail.Prune.Ranges

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail.Prune.Ranges.Scored

def run : IO Unit := do
  IO.println "symbols,positions,units,stages,filtered,tried,calls,period,bytes"
  for n in [1,2,3,5,7,9] do
    for len in [0,1,7,9,17,33,65,129,260,512] do
      let xs := if n == 9 && len == 260 then Witness.row else
        (List.range len).map fun i => (i/7+i%2)%n
      let ref := Ranges.complete defaultPolicy n xs
      let g := Ranges.start n xs
      let k := Ranges.budget len
      let first := Scored.run .immediate defaultPolicy n len g k
      let last := Scored.run .delayed defaultPolicy n len g k
      unless first.state == ref.state && last.state == ref.state &&
          first.table.masks == ref.table.masks && last.table.masks == ref.table.masks &&
          first.doubles == ref.doubles && last.doubles == ref.doubles do
        throw <| IO.userError "cursor"
      let m := first.state.cost
      IO.println s!"{n},{len},{k},{first.doubles},{m.rejected},{m.solved},{m.calls},{first.state.best.unit},{first.state.best.bytes}"

end Experiments.MTLoopStudy
