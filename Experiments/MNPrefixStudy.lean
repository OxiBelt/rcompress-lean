import RCompress.Formats.Brotli.Snapshots.Order.PermutationOracle
import RCompress.Formats.Brotli.Snapshots.Order.RankPrefix

namespace Experiments.MNPrefixStudy

open RCompress RCompress.Brotli RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.OrderDP

open RCompress.Brotli.Snapshots.OrderDP.Pages

def run : IO Unit := do
  IO.println "symbols,orders,pages,tests,covered"
  for n in [:7] do
    let options := alternatives n
    let mut checks := 0
    let mut covered := 0
    for order in options do
      for mask in [:2^n] do
        let page := OrderDP.members n mask
        let xs := page ++ page.reverse
        let w := Pages.width order xs
        for d in [:5] do
          let early := order.take (2^d)
          let all := page.all early.contains
          unless all == (w ≤ d) && w ≤ Snapshots.bits n do throw <| IO.userError "prefix"
          if all then covered := covered+1
          checks := checks+1
    IO.println s!"{n},{options.length},{2^n},{checks},{covered}"

end Experiments.MNPrefixStudy
