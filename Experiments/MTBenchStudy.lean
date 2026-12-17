import RCompress.Formats.Brotli.Snapshots.ReadOnlyRows
import RCompress.Formats.Brotli.Snapshots.Order.MaskFrontiers

namespace Experiments.MTBenchStudy

open RCompress RCompress.Brotli RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.OrderDP

open RCompress.Brotli.Snapshots.OrderDP.Pages

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail.Prune

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail.Prune.Ranges

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail.Prune.Ranges.Scored

def run : IO Unit := do
  let some std := Brotli.standard | throw <| IO.userError "dictionary"
  IO.println "length,positions,labels,periods,paid,calls,base,early,late,waste,extra,earlyPeak,latePeak,earlyTotal,lateTotal,bytes,frontier"
  for n in [4:25] do
    let vs := Palette.labels .flat (Palette.batch std.dict.words 2048 n)
    let base := vs.eraseDups
    let xs := Palette.ranks base vs
    let k := base.length
    let m := Ranges.budget vs.length
    let a := Scored.audit .immediate defaultPolicy k xs m
    let b := Scored.audit .delayed defaultPolicy k xs m
    let z := a.cost
    let state := a.cursor.state
    let wire := emit base vs state.best
    let setup := vs.length+(Ranges.groups xs)*(3*m.log2+1)
    let above := if z.early < z.late then
        (if z.peakEarly == z.peakLate then "early" else "both")
      else if z.early == z.late && z.peakEarly == z.peakLate then "both" else "late"
    unless b.cost == z && state == b.cursor.state && z.early+z.extra == z.late+2*z.waste &&
        z.peakLate ≤ z.peakEarly && z.peakEarly ≤ Ranges.groups xs &&
        setup+z.early == (rollingCost xs.length).traffic+2*Ranges.taps xs.length (Tail.periods xs.length) do
      throw <| IO.userError "comparison"
    for (y,i) in vs.zipIdx do
      unless wire.lookup i == some y do throw <| IO.userError "payload"
    IO.println s!"{n},{vs.length},{k},{m},{state.cost.solved},{state.cost.calls},{setup},{z.early},{z.late},{z.waste},{z.extra},{z.peakEarly},{z.peakLate},{setup+z.early},{setup+z.late},{wire.bytes},{above}"

end Experiments.MTBenchStudy
