import RCompress.Formats.Brotli.Snapshots.Order.PermutationOracle
import RCompress.Formats.Brotli.Snapshots.Order.PageFamily

namespace Experiments.MPFamilyStudy

open RCompress RCompress.Brotli RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.OrderDP

open RCompress.Brotli.Snapshots.OrderDP.Pages

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail

def run : IO Unit := do
  IO.println "labels,prior,tail,orders,minWidth,minPrior,minBytes,maxBytes"
  for n in [:8] do
    let orders := alternatives n
    for b in [0,1,4,16] do
      let earlier := (List.range b).map fun i => OrderDP.members n ((i*i+3*i+7)%2^n)
      for tail in [[],OrderDP.members n 1,List.range n] do
        let f := Family.mk earlier tail
        let mut sw := 1000
        let mut p := 1000
        let mut best := 1000
        let mut worst := 0
        for order in orders do
          let z := f.point order
          unless z.total == sumWidth (earlier++[tail]) order && z.last ≤ bits n &&
              z.prior ≤ b*bits n do throw <| IO.userError "coordinates"
          sw := min sw z.total
          p := min p z.prior
          best := min best (f.price 1 order)
          worst := max worst (f.price 1 order)
        IO.println s!"{n},{b},{tail.length},{orders.length},{sw},{p},{best},{worst}"

end Experiments.MPFamilyStudy
