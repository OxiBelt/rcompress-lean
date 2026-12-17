import RCompress.Formats.Brotli.Snapshots.Order.PermutationOracle
import RCompress.Formats.Brotli.Snapshots.Order.MiddleConstraint

namespace Experiments.MPBonusStudy

open RCompress RCompress.Brotli RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.OrderDP

open RCompress.Brotli.Snapshots.OrderDP.Pages

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail

def run : IO Unit := do
  IO.println "labels,kind,prior,ordersEligible,best,chosenPrior,chosenLast,bonus,smallBonus,rejectedTie"
  for n in [0,1,2,3,4,5,6,7] do
    let orders := alternatives n
    for k in [0,1,2,7,16,63] do
      for kind in [:3] do
        let ps := List.replicate k (List.range (min 4 n))
        let tail := if kind == 0 then List.range n
                    else if n == 0 then [] else if kind == 1 then [n-1] else [0]
        let f := Family.mk ps tail
        let q := f.point (solve n (f.middle n))
        let ps := orders.map f.point
        let eligible := ps.filter fun p => p.last ≤ 2
        let best := (eligible.map Point.prior).foldl min (4*k+1)
        if !eligible.isEmpty && !(q.last ≤ 2 && q.prior == best) then
          throw <| IO.userError "constraint lost"
        let tie := ps.any fun p => p.last > 2 && p.prior+k == best
        if n == 5 && kind == 1 && !tie then throw <| IO.userError "missing tie"
        IO.println s!"{n},{kind},{k},{eligible.length},{best},{q.prior},{q.last},{f.prize},{k},{tie}"

end Experiments.MPBonusStudy
