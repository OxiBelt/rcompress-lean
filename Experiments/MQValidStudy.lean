import RCompress.Formats.Brotli.Snapshots.Order.PageOffer

namespace Experiments.MQValidStudy

open RCompress RCompress.Brotli RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.OrderDP

open RCompress.Brotli.Snapshots.OrderDP.Pages

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail.Prune

def run : IO Unit := do
  IO.println "labels,rows,unit,prior,tail,lower,minimum,requests,bytesSaved"
  for k in [1,2,4,7,9] do
    for n in [0,1,8,16,24,33,71,129] do
      let xs := (List.range n).map fun i => (i/11+i*i)%k
      for u in [1,2,3,7] do
        let f := family u xs
        let low := Prune.estimate k u f
        let a := assess defaultPolicy k u f
        let some r := orderFor defaultPolicy k u xs | throw <| IO.userError "guard"
        let p := (Page.Ends.build u (rank r.order xs)).bytes
        let original := (Page.Ends.build u xs).bytes
        unless low ≤ a.row.bytes && a.row.bytes == p && a.row.order == r.order &&
            a.calls == r.trace.length && p ≤ original do throw <| IO.userError "assess"
        IO.println s!"{k},{n},{u},{f.earlier.length},{f.terminal.length},{low},{p},{a.calls},{original-p}"

end Experiments.MQValidStudy
