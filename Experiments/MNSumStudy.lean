import RCompress.Formats.Brotli.Snapshots.Order.PrefixVolume
import RCompress.Formats.Brotli.Snapshots.Order.CountIntervals

namespace Experiments.MNSumStudy

open RCompress RCompress.Brotli RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.OrderDP

open RCompress.Brotli.Snapshots.OrderDP.Pages

def run : IO Unit := do
  IO.println "symbols,thresholds,subsetTerms,orderPrice,directPrice,indicatorChecks"
  for n in [:17] do
    let order := (List.range n).reverse
    for d in [:7] do
      let components := List.range d
      let f := fun i m : Nat =>
        if Pages.cardinal n m == 2^i then m%19+1 else 0
      let reward := fun m => (components.map (fun i => f i m)).sum
      let value := objective reward order
      let ref := (components.map (fun i => objective (f i) order)).sum
      let direct := (components.map fun i =>
         if 2^i ≤ n then key (order.take (2^i))%19+1 else 0).sum
      unless value == ref && direct == value do throw <| IO.userError "distribution"
      for k in [:33] do
        unless ((components.filter (fun j => k ≤ j)).length == d-k) do
          throw <| IO.userError "sum"
      IO.println s!"{n},{d},{n*d},{value},{direct},33"

end Experiments.MNSumStudy
