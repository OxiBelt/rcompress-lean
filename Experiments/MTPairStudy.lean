import RCompress.Formats.Brotli.Snapshots.Order.RootProposal

namespace Experiments.MTPairStudy

open RCompress RCompress.Brotli RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.OrderDP

open RCompress.Brotli.Snapshots.OrderDP.Pages

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail.Prune

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail.Prune.Ranges

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail.Prune.Ranges.Scored

def run : IO Unit := do
  IO.println "symbols,positions,unit,left,right,chosen,price,tied"
  for n in [1,2,3,5,7,9] do
    for len in [0,1,8,15,33,65,129,260] do
      let xs := (List.range len).map fun i => (i/11+i%2)%n
      for u in [1,2,3,4] do
        let f := family u xs
        let a := f.prepare Zeta.units 3 2048 n
        let x := sumOrder n f.earlier.length (Scored.root a .sum)
        let y := bodyOrder n f.earlier.length (Scored.root a .body)
        let l := emitted u xs x.order
        let r := emitted u xs y.order
        let z := Scored.earlier u f.terminal.length f.pages x y
        let row := (publish u f.terminal.length f.pages 2 z).row
        unless row.bytes == min l r && row.order == f.better u x.order y.order &&
            (l != r || row.order == x.order) do throw <| IO.userError "tie"
        let which := if row.order == x.order then "first" else "second"
        IO.println s!"{n},{len},{u},{l},{r},{which},{row.bytes},{l == r}"

end Experiments.MTPairStudy
