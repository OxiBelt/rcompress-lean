import RCompress.Formats.Brotli.Snapshots.Order.FilterStability

namespace Experiments.MQEqualStudy

open RCompress RCompress.Brotli RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.OrderDP

open RCompress.Brotli.Snapshots.OrderDP.Pages

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail.Prune

def run : IO Unit := do
  IO.println "symbols,length,order,period,bytes,callsA,callsB,identical"
  for n in [2,3,4,6,8] do
    for len in [7,17,33,65,129,260] do
      let xs := (List.range len).map fun i => ((i/11)+13*(i/32)+i%2)%n
      let opts := Tail.periods len
      let p : Tail.Policy := ⟨⟨5,1,1,0,2,1⟩,5,131072⟩
      let q : Tail.Policy := ⟨Zeta.units,1,0⟩
      for (us,id) in [opts,opts.reverse,Tail.powers++opts].zipIdx do
        let a := Prune.sweep independent p n xs us
        let b := Prune.sweep zeroBound q n xs us
        let wire := fun z : Proposal =>
          match Page.Ends.encode z.unit (rank z.order xs) with
          | .single _ s => (#[],s.bytes)
          | .sliced f => (f.index.bytes,f.data)
        let same := a.best == b.best && wire a.best == wire b.best
        unless same do throw <| IO.userError "different wire"
        IO.println s!"{n},{len},{id},{a.best.unit},{a.best.bytes},{a.cost.calls},{b.cost.calls},{same}"

end Experiments.MQEqualStudy
