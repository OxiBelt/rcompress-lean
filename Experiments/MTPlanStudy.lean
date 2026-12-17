import RCompress.Formats.Brotli.Snapshots.Order.RootPlan

namespace Experiments.MTPlanStudy

open RCompress RCompress.Brotli RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.OrderDP

open RCompress.Brotli.Snapshots.OrderDP.Pages

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail.Prune

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail.Prune.Ranges

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail.Prune.Ranges.Scored

def run : IO Unit := do
  IO.println "labels,rows,unit,pages,requests,bytes,sameOrder"
  for n in [1,2,3,4,5,7,8,9] do
    for len in [0,1,8,9,16,17,33,129,260] do
      let xs := if n == 9 && len == 260 then Witness.row else
        (List.range len).map fun i => (i/13+i%2)%n
      for u in [1,2,3,4] do
        let f := family u xs
        let a := f.prepare Zeta.units 1 512 n
        let x := Scored.plan n f.earlier.length f.terminal.length u (Scored.root a)
        let ref := assess defaultPolicy n u f
        unless x == ref && (n > 8 || x.calls ≤ 2) &&
            (f.terminal.length != 8*u || x.calls == 1) do throw <| IO.userError "plan"
        IO.println s!"{n},{len},{u},{f.pages},{x.calls},{x.row.bytes},{x.row.order == ref.row.order}"

end Experiments.MTPlanStudy
