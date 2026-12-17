import RCompress.Formats.Brotli.Snapshots.Order.GatherLedger

namespace Experiments.MTMeterStudy

open RCompress RCompress.Brotli RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.OrderDP

open RCompress.Brotli.Snapshots.OrderDP.Pages

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail.Prune

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail.Prune.Ranges

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail.Prune.Ranges.Scored

def run : IO Unit := do
  IO.println "symbols,positions,periods,solved,early,late,waste,extra,peakEarly,peakLate,bytes"
  for n in [1,2,3,5,7,9] do
    for len in [0,1,7,9,16,17,33,65,129,260] do
      let xs := if n == 9 && len == 260 then Witness.row else
        (List.range len).map fun i => (i/11+i%2)%n
      let k := Ranges.budget len
      let a := Scored.audit .immediate defaultPolicy n xs k
      let b := Scored.audit .delayed defaultPolicy n xs k
      let r := Prune.sweep independent defaultPolicy n xs (Tail.periods len)
      let c := a.cost
      unless a.cursor.state == r && b.cursor.state == r && b.cost == c &&
          c.early+c.extra == c.late+2*c.waste &&
          c.early == Ranges.requests len+2*Ranges.taps len (Tail.periods len) do
        throw <| IO.userError "ledger"
      IO.println s!"{n},{len},{k},{r.cost.solved},{c.early},{c.late},{c.waste},{c.extra},{c.peakEarly},{c.peakLate},{r.best.bytes}"

end Experiments.MTMeterStudy
