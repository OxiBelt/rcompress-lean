import RCompress.Algorithms.Waves.ProbePermute
import RCompress.Formats.Brotli.Snapshots.Order.OptimalExtension

namespace Experiments.MMOptimalStudy

open RCompress RCompress.Brotli RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.OrderDP

open RCompress.LZ.Wave.Joint.Probe.Normal

def run : IO Unit := do
  IO.println "labels,prices,compared,prior,largest,tied"
  for n in [:8] do
    let xs := List.range n
    let all := enumerate n xs
    let mut largest := 0
    let mut tied := 0
    for seed in [:16] do
      let gain := fun m => (m*m+seed*m*7+3)%31
      let prev := fun i =>
        let old := enumerate (n-1) (xs.erase i)
        let c := old.foldl (fun (best : Cell) order =>
          let price := OrderDP.objective gain order
          if price ≥ best.total then Cell.mk price order.reverse else best) (Cell.mk 0 [])
        c
      let y := extend (gain (key xs)) xs prev
      let charges := all.map (OrderDP.objective gain)
      unless all.contains y.rev.reverse && charges.foldl max 0 == y.total &&
          y.total == OrderDP.objective gain y.rev.reverse do throw <| IO.userError "choice"
      largest := max largest y.total
      if charges.count y.total > 1 then tied := tied+1
    IO.println s!"{n},16,{all.length*16},{n*16},{largest},{tied}"

end Experiments.MMOptimalStudy
