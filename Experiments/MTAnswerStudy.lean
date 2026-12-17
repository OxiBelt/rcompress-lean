import RCompress.Formats.Brotli.Snapshots.Order.RootRefinement

namespace Experiments.MTAnswerStudy

open RCompress RCompress.Brotli RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.OrderDP

open RCompress.Brotli.Snapshots.OrderDP.Pages

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail.Prune

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail.Prune.Ranges

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail.Prune.Ranges.Scored

def run : IO Unit := do
  IO.println "labels,unit,entries,orders,requests,quote,oracle,direct"
  for n in [1:7] do
    for u in [1,2,3,4] do
      for t in [0,1,7] do
        let len := 8*u*3+t
        let xs := (List.range len).map fun i => (i/(8*u)+i%3)%n
        let f := family u xs
        let a := f.prepare Zeta.units 3 1024 n
        let plan := Scored.plan n f.earlier.length f.terminal.length u (Scored.root a)
        let ref := emitted u xs (brute n u xs)
        let got := emitted u xs plan.row.order
        let base := emitted u xs (List.range n)
        unless plan.row.bytes == ref && got == ref && ref ≤ base do
          throw <| IO.userError "physical"
        IO.println s!"{n},{u},{len},{(alternatives n).length},{plan.calls},{got},{ref},{base}"

end Experiments.MTAnswerStudy
