import RCompress.Formats.Brotli.Snapshots.Order.CountingStep

namespace Experiments.MOStageStudy

open RCompress RCompress.Brotli RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.OrderDP

open RCompress.Brotli.Snapshots.OrderDP.Pages

open RCompress.Brotli.Snapshots.OrderDP.Pages.Zeta

def run : IO Unit := do
  IO.println "labels,pages,distinct,stage,total,maxCell,distinctTotal"
  for n in [:9] do
    let xs := (List.range (2^n)).flatMap fun i => List.replicate ((i+1)%4+1) i
    let dirs := xs.eraseDups
    for k in [:n+1] do
      let mut amount := 0
      let mut distinct := 0
      let mut peak := 0
      for m in [:2^n] do
        let got := Zeta.count xs k m
        let check := if k == 0 then xs.count m else
          Zeta.count xs (k-1) m + if m.testBit (k-1) then Zeta.count xs (k-1) (drop m (k-1)) else 0
        unless got == check do throw <| IO.userError "page recurrence"
        if k == n && got != xs.countP (fun x => contains x m) then
          throw <| IO.userError "direct coverage"
        amount := amount + got
        distinct := distinct + Zeta.count dirs k m
        peak := max peak got
      IO.println s!"{n},{xs.length},{dirs.length},{k},{amount},{peak},{distinct}"

end Experiments.MOStageStudy
