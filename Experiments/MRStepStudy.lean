import RCompress.Formats.Brotli.Snapshots.Order.SupportDouble

namespace Experiments.MRStepStudy

open RCompress RCompress.Brotli RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.OrderDP

open RCompress.Brotli.Snapshots.OrderDP.Pages

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail.Prune

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail.Prune.Ranges

def run : IO Unit := do
  IO.println "positions,groups,level,span,joined,zeroExtended,largest"
  for n in [0,1,7,8,9,17,31,63,129,511,1025] do
    let xs := (List.range n).map fun i => (i/23+i%2)%16
    let raw := xs.toArray
    let mut a := Ranges.seed Zeta.word xs
    for k in [:9] do
      let s := 2^k
      unless a == Ranges.level Zeta.word xs k do throw <| IO.userError "layers"
      let mut high := 0
      let mut blank := 0
      for j in [:a.size] do
        let v := key (raw.extract (8*j) (8*(j+s))).toList
        unless Zeta.word.read a j == v do throw <| IO.userError "union"
        high := max high v
        if a.size ≤ j+s then blank := blank+1
      IO.println s!"{n},{a.size},{k},{s},{a.size},{blank},{high}"
      a := Ranges.parallel Zeta.word a s

end Experiments.MRStepStudy
