import RCompress.Formats.Brotli.Snapshots.Order.PermutationOracle
import RCompress.Formats.Brotli.Snapshots.Order.ShortOrders

namespace Experiments.MPFillStudy

open RCompress RCompress.Brotli RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.OrderDP

open RCompress.Brotli.Snapshots.OrderDP.Pages

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail

def run : IO Unit := do
  IO.println "labels,prior,terminal,orders,leftPrice,rightPrice,centerPrice,minimum,masked"
  for n in [:8] do
    let all := alternatives n
    for k in [0,1,2,5,16,25] do
      let ps := (List.range k).map fun i => OrderDP.members n ((i*i*17+1)%2^n)
      for j in [0,1,3] do
        let f := Family.mk ps (OrderDP.members n (j%2^n))
        let bank := f.prepare Zeta.units 3 4096 n
        let l := bank.assign .sum
        let r := bank.assign .body
        let c := bank.assign .two
        let prices := all.map (f.price 1)
        let x := f.price 1 l
        let y := f.price 1 r
        let z := f.price 1 c
        let best := prices.foldl min 1000
        unless [l,r,c].all all.contains && min (min x y) z == best do throw <| IO.userError "triple"
        IO.println s!"{n},{k},{f.terminal.length},{all.length},{x},{y},{z},{best},{bank.prior.extra}"

end Experiments.MPFillStudy
