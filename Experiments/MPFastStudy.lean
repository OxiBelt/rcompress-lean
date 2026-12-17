import RCompress.Formats.Brotli.Snapshots.Order.PermutationOracle
import RCompress.Formats.Brotli.Snapshots.Order.PrunedOrders

namespace Experiments.MPFastStudy

open RCompress RCompress.Brotli RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.OrderDP

open RCompress.Brotli.Snapshots.OrderDP.Pages

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail

def run : IO Unit := do
  IO.println "labels,seed,prior,tail,unit,price,requests,refPrice,orders"
  for n in [:8] do
    let all := alternatives n
    for seed in [:12] do
      let k := seed%5+1
      let u := seed%4+1
      let ps := (List.range k).map fun i => OrderDP.members n ((i*i*31+7*seed+3*i)%2^n)
      let last := if n == 0 then [] else List.replicate (seed%8+1) (seed%n)
      let f := Family.mk ps last
      let a := f.search Zeta.units 1 0 n u
      let b := f.search ⟨5,1,1,0,1,1⟩ 3 131072 n u
      let cost := f.price u a.order
      let low := (all.map (f.price u)).foldl min 10000
      unless a == b && all.contains a.order && cost == low do throw <| IO.userError "adaptive optimum"
      IO.println s!"{n},{seed},{k},{last.length},{u},{cost},{a.trace.length},{low},{all.length}"

end Experiments.MPFastStudy
