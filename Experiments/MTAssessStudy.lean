import RCompress.Formats.Brotli.Snapshots.Order.MaskOffers

namespace Experiments.MTAssessStudy

open RCompress RCompress.Brotli RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.OrderDP

open RCompress.Brotli.Snapshots.OrderDP.Pages

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail.Prune

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail.Prune.Ranges

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail.Prune.Ranges.Scored

def run : IO Unit := do
  IO.println "symbols,positions,unit,pages,labelsRemoved,minimum,calls,sameWitness"
  for k in [1,2,3,5,7,9] do
    for n in [8,17,33,65,129,260] do
      let xs := if n == 260 && k == 9 then Witness.row else
        (List.range n).map fun i => ((i/13+i%2)*17)%k
      let mut b := Ranges.seedRow xs
      for u in [1:6] do
        let f := family u xs
        let g := Family.mk (f.earlier.map fun ys => ys.reverse.eraseDups) f.terminal.reverse
        let r := trial defaultPolicy k n u b
        let old := assess defaultPolicy k u f
        let alt := assess defaultPolicy k u g
        let removed := f.earlier.flatten.length-g.earlier.flatten.length
        unless r == old && r == alt && r.row.bytes == emitted u xs r.row.order do
          throw <| IO.userError "summary only"
        IO.println s!"{k},{n},{u},{f.pages},{removed},{r.row.bytes},{r.calls},{r == old}"
        b := Ranges.update b u

end Experiments.MTAssessStudy
