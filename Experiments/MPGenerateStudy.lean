import RCompress.Formats.Brotli.Snapshots.Order.PermutationOracle
import RCompress.Formats.Brotli.Snapshots.Order.WeightedReward

namespace Experiments.MPGenerateStudy

open RCompress RCompress.Brotli RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.OrderDP

open RCompress.Brotli.Snapshots.OrderDP.Pages

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail

def run : IO Unit := do
  IO.println "labels,seed,pages,orders,leftPrior,leftLast,rightPrior,rightLast,differentPoint"
  for n in [:8] do
    let orders := alternatives n
    for seed in [:9] do
      let ps := (List.range (seed+1)).map fun i =>
        OrderDP.members n ((i*7+i*i+3*seed+5)%2^n)
      let last := OrderDP.members n ((2^(seed%(n+1))+seed)%2^n)
      let f := Family.mk ps last
      let x := f.point (solve n (f.extreme n 4))
      let y := f.point (solve n (f.extreme n 1))
      for order in orders do
        let q := f.point order
        unless x.total ≤ q.total && (x.total != q.total || x.prior ≤ q.prior) &&
            y.prior ≤ q.prior && (y.prior != q.prior || y.total ≤ q.total) do
          throw <| IO.userError "anchor"
      IO.println s!"{n},{seed},{f.pages},{orders.length},{x.prior},{x.last},{y.prior},{y.last},{x != y}"

end Experiments.MPGenerateStudy
