import RCompress.Formats.Brotli.Snapshots.Order.RollingMinimum

namespace Experiments.MQFoldStudy

open RCompress RCompress.Brotli RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.OrderDP

open RCompress.Brotli.Snapshots.OrderDP.Pages

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail.Prune

def run : IO Unit := do
  IO.println "labels,rows,menu,visits,skipped,rejected,solved,calls,changes,best,price,unfiltered"
  for n in [1,2,3,4,7] do
    for len in [0,1,16,17,47,129,256] do
      let xs := (List.range len).map fun i => (i/13+i%2)%n
      let units := Tail.periods len
      let plans := [[],units,units.reverse,0::(units++units.reverse++[len+1])]
      for (us,k) in plans.zipIdx do
        let a := Prune.sweep independent defaultPolicy n xs us
        let b := Prune.sweep zeroBound defaultPolicy n xs us
        let m := a.cost
        unless a.best == b.best && m.calls ≤ b.cost.calls && m.outside+m.rejected+m.solved == us.length &&
            m.improvements ≤ m.solved && m.solved ≤ m.calls && m.calls ≤ 3*m.solved do
          throw <| IO.userError "scan"
        IO.println s!"{n},{len},{k},{us.length},{m.outside},{m.rejected},{m.solved},{m.calls},{m.improvements},{a.best.unit},{a.best.bytes},{b.cost.calls}"

end Experiments.MQFoldStudy
