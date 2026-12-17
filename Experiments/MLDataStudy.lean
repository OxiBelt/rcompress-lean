import RCompress.Formats.Brotli.Builtin
import RCompress.Formats.Brotli.Snapshots.ReadOnlyRows
import RCompress.Formats.Brotli.Snapshots.Pages.LayoutStudy

namespace Experiments.MLDataStudy

open RCompress RCompress.Brotli RCompress.Wire RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.Page

def run : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "standard"
  let w := s.dict.words
  IO.println "base,words,order,period,payload,probes,traffic,extracts,peakProbes,peakBytes,peakExtracts"
  for n in [4:25] do
    let vs := Palette.labels .compact (Palette.batch w 2048 n)
    let base := vs.eraseDups
    let chosen := Ends.winner vs base Ends.units
    let row := Ends.outcome vs base Ends.units
    let mut cost := Palette.Access.mk 0 0 0
    let mut probes := 0
    let mut peak := 0
    let mut bits := 0
    for (v,i) in vs.zipIdx do
      let a := Ends.query row i
      unless a.probes ≤ 3 && a.bytes ≤ 16 && a.extracts ≤ 4 && row.lookup i == some v do
        throw <| IO.userError "work"
      cost := Palette.plus cost a
      probes := max probes a.probes
      peak := max peak a.bytes
      bits := max bits a.extracts
    let ix := Page.menu.idxOf chosen.order
    IO.println s!"{n},{vs.length},{ix},{8*chosen.size},{row.bytes},{cost.probes},{cost.bytes},{cost.extracts},{probes},{peak},{bits}"

end Experiments.MLDataStudy
