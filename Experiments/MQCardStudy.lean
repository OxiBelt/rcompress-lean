import RCompress.Formats.Brotli.Snapshots.Order.SupportPrice

namespace Experiments.MQCardStudy

open RCompress RCompress.Brotli RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.OrderDP

open RCompress.Brotli.Snapshots.OrderDP.Pages

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail.Prune

def run : IO Unit := do
  IO.println "labels,kind,pages,orders,floor,minimum,maximum,slack"
  for n in [:8] do
    let orders := alternatives n
    for kind in [:4] do
      for b in [1,2,4,8,16] do
        let ps := (List.range b).map fun i =>
          let mask := match kind with
          | 0 => 0
          | 1 => 1
          | 2 => 2^(i%n)
          | _ => (29*i*i+5*i+1)%2^n
          let ids := OrderDP.members n mask
          ids ++ ids.reverse
        let f := Family.mk ps []
        let l := (Prune.floor n f).prior
        let actual := orders.map (sumWidth ps)
        let best := actual.foldl min 10000
        let worst := actual.foldl max 0
        unless l ≤ best && (kind != 2 || n < 2 || b < 2 || l < best) do
          throw <| IO.userError "page floor"
        IO.println s!"{n},{kind},{b},{orders.length},{l},{best},{worst},{best-l}"

end Experiments.MQCardStudy
