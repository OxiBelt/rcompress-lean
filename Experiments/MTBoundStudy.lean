import RCompress.Formats.Brotli.Snapshots.Order.MaskTotals

namespace Experiments.MTBoundStudy

open RCompress RCompress.Brotli RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.OrderDP

open RCompress.Brotli.Snapshots.OrderDP.Pages

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail.Prune

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail.Prune.Ranges

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail.Prune.Ranges.Scored

def run : IO Unit := do
  IO.println "rows,periods,policy,early,late,bonus,waste,earlyPeak,latePeak"
  for n in [0,1,9,17,33,65,129,260,512,1024,2048,32768] do
    for kind in [:5] do
      let mut bill : Ledger := {}
      let mut x := 0
      let mut y := 0
      for u in Tail.periods n do
        let paid := kind == 0 || (kind == 1 && u%2 == 0) ||
          (kind == 2 && u == 2^u.log2) || (kind == 3 && u != 2^u.log2)
        bill := recordCost bill n u paid
        let pages := Page.amount (8*u) n
        for _ in [:pages] do
          let reads := if u == 2^u.log2 then 1 else 2
          x := x+reads+2
          y := y+reads+(if paid then reads+1 else 0)
      unless x == bill.early && y == bill.late && x+bill.extra == y+2*bill.waste &&
          bill.peakLate ≤ bill.peakEarly do throw <| IO.userError "timing"
      IO.println s!"{n},{Ranges.budget n},{kind},{x},{y},{bill.extra},{bill.waste},{bill.peakEarly},{bill.peakLate}"

end Experiments.MTBoundStudy
