import RCompress.Formats.Brotli.Snapshots.ReadOnlyRows
import RCompress.Formats.Brotli.Snapshots.Order.PeriodSavings

namespace Experiments.MQEvaluateStudy

open RCompress RCompress.Brotli RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.OrderDP

open RCompress.Brotli.Snapshots.OrderDP.Pages

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail.Prune

def run : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "dictionary"
  IO.println "length,order,periods,policyTests,calls,cells,choices,attempts,improvements,period,bytes,dyadic,frontier"
  for n in [4:25] do
    let vs := Palette.labels .flat (Palette.batch s.dict.words 2048 n)
    let base := vs.eraseDups
    let k := base.length
    let us := Tail.periods vs.length
    let entries := [("up",us),("dyadic",priority Tail.powers.contains us),
      ("medium",priority (fun u => 3 ≤ u && u ≤ 8) us),
      ("odd",priority (fun u => 3 ≤ u && u%2 == 1 && u ≤ 9) us)]
    let ref := (Pages.standard base vs).2.bytes
    let mut low := ref
    let mut rows := #[]
    for (name,plan) in entries do
      let x := propose independent defaultPolicy plan base vs
      let m := x.cost
      let wire := emit base vs x.best
      let size := wire.bytes
      if name == "up" then low := size
      unless size == low && size ≤ ref && m.trials == us.length do
        throw <| IO.userError "schedule"
      let checks := if name == "up" then 0 else 2*us.length
      rows := rows.push (name,checks,m,x.best.unit*8,size)
    for (name,checks,m,u,sz) in rows do
      let dominated := rows.any fun (_,c,q,_,_) =>
        c ≤ checks && q.calls ≤ m.calls && q.solved ≤ m.solved &&
        (c < checks || q.calls < m.calls || q.solved < m.solved)
      IO.println s!"{n},{name},{us.length},{checks},{m.calls},{m.cells k},{m.transitions k},{m.solved},{m.improvements},{u},{sz},{ref},{!dominated}"

end Experiments.MQEvaluateStudy
