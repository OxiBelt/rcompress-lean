import RCompress.Formats.Brotli.Snapshots.Order.FilterDominance

namespace Experiments.MQFewerStudy

open RCompress RCompress.Brotli RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.OrderDP

open RCompress.Brotli.Snapshots.OrderDP.Pages

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail.Prune

def run : IO Unit := do
  IO.println "labels,length,phase,solved,calls,price,previousCalls,saved"
  let partialBound : Prune.Filter := ⟨fun n u f => Prune.estimate n u f/2,by
    intro n u f o ok size perm
    exact Nat.le_trans (Nat.div_le_self ..) (optimistic ok size perm)⟩
  for n in [1,2,4,6,9] do
    for len in [7,16,65,129,193,257] do
      let xs := (List.range len).map fun i => ((i/17+i%3)*71)%n
      let us := [1,4,8,3]++Tail.periods len
      let mut old := Prune.sweep zeroBound defaultPolicy n xs us
      for (bound,id) in [zeroBound,partialBound,independent].zipIdx do
        let a := Prune.sweep bound defaultPolicy n xs us
        unless a.best == old.best && a.cost.solved ≤ old.cost.solved &&
            a.cost.calls ≤ old.cost.calls do throw <| IO.userError "nonmonotone"
        IO.println s!"{n},{len},{id},{a.cost.solved},{a.cost.calls},{a.best.bytes},{old.cost.calls},{old.cost.calls-a.cost.calls}"
        old := a

end Experiments.MQFewerStudy
