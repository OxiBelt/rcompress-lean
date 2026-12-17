import RCompress.Formats.Brotli.Snapshots.Order.SweepBound

namespace Experiments.MQCountStudy

open RCompress RCompress.Brotli RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.OrderDP

open RCompress.Brotli.Snapshots.OrderDP.Pages

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail.Prune

def run : IO Unit := do
  IO.println "labels,rows,offers,eligible,improvements,rejected,solved,calls,limit"
  for k in [1,2,3,5,8,9] do
    for n in [0,7,8,9,63,64,65,128,175] do
      let xs := (List.range n).map fun i => (i/9+i*i*71)%k
      let us := 0::(Tail.powers ++ Tail.periods n ++ [n+1])
      let mut st : Prune.State := {best := Prune.plain k xs}
      let mut changes := 0
      let mut seen := 0
      for u in us do
        let next := Prune.advance independent defaultPolicy k xs st u
        if u > 0 && 8*u < n then seen := seen+1
        if next.best.bytes < st.best.bytes then changes := changes+1
        st := next
        let m := st.cost
        unless m.improvements == changes && m.trials == seen && m.solved ≤ m.calls &&
            m.calls ≤ 3*(seen-m.rejected) do throw <| IO.userError "prefix accounting"
      let m := st.cost
      IO.println s!"{k},{n},{us.length},{seen},{changes},{m.rejected},{m.solved},{m.calls},{3*(seen-m.rejected)}"

end Experiments.MQCountStudy
