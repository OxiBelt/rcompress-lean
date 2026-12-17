import RCompress.Formats.Brotli.Snapshots.Order.ProposedOrder

namespace Experiments.MQOrderStudy

open RCompress RCompress.Brotli RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.OrderDP

open RCompress.Brotli.Snapshots.OrderDP.Pages

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail.Prune

def run : IO Unit := do
  IO.println "labels,rows,candidates,swaps,ties,bytes,unit,ordersRetained"
  for k in [1:8] do
    for n in [0,7,8,9,32,65,129] do
      let xs := (List.range n).map fun i => ((i/7+i*i)%k)
      let base := Prune.plain k xs
      let mut best := base
      let mut low := Page.charge xs
      let mut swaps := 0
      let mut ties := 0
      for u in [1,2,3,4,7] do
        let some r := orderFor defaultPolicy k u xs | throw <| IO.userError "order"
        let q := (family u xs).price u r.order
        let next := prefer best ⟨u,r.order,q⟩
        let emitted := (Page.Ends.encode u (rank r.order xs)).bytes
        if emitted == best.bytes then
          unless next == best do throw <| IO.userError "unstable tie"
          ties := ties+1
        if next != best then swaps := swaps+1
        best := next
        low := min low emitted
      unless best.bytes == low && (Page.Ends.encode best.unit (rank best.order xs)).bytes == low do
        throw <| IO.userError "price only"
      IO.println s!"{k},{n},{6},{swaps},{ties},{low},{best.unit},{best.order.length}"

end Experiments.MQOrderStudy
