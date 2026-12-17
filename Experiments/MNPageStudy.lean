import RCompress.Formats.Brotli.Snapshots.Order.PermutationOracle
import RCompress.Formats.Brotli.Snapshots.Order.WidthSum

namespace Experiments.MNPageStudy

open RCompress RCompress.Brotli RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.OrderDP

open RCompress.Brotli.Snapshots.OrderDP.Pages

def run : IO Unit := do
  IO.println "labels,seed,pages,orders,bestWidth,worstWidth,defaultWidth,reward"
  for n in [:8] do
    let all := OrderDP.alternatives n
    for seed in [:12] do
      let ps := (List.range (seed+1)).map fun i =>
        let ids := (i*i*31+seed+3*i+1)%2^n
        let a := OrderDP.members n ids
        a++a.reverse
      let chosen := Pages.best n ps
      let target := sumWidth ps chosen
      let costs := all.map (sumWidth ps)
      let score := objective (Pages.reward n ps) chosen
      unless all.contains chosen && costs.foldl min 10000 == target &&
          target+score == ps.length*Snapshots.bits n do throw <| IO.userError "minimum"
      let start := sumWidth ps (List.range n)
      IO.println s!"{n},{seed},{ps.length},{all.length},{target},{costs.foldl max 0},{start},{score}"

end Experiments.MNPageStudy
