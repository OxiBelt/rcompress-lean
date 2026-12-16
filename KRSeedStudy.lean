import RCompress.Formats.Zstd.Templates.Schedule.Robust.NestedLoss
import RCompress.Formats.Zstd.Templates.Schedule.Robust.VirtualProbe

open RCompress Zstd Templates Templates.Schedule Templates.Schedule.Robust

def main : IO Unit := do
  IO.println "state,probeBytes,syntheticEdits,realEdits,contexts,tickets"
  let contexts := [scan none [],scan (some 239) (jobs Nested.source)]
  for s in states do
    let extra := seed s
    let j := gate s
    for l in contexts do
      let a := advance l extra
      let b := advance l j
      unless a.rows == b.rows && a.base == b.base && a.count == b.count do
        throw <| IO.userError "seed"
    IO.println s!"{(s.map Fin.val).getD 241},{(probe s).length},{(active extra).length},{(active j).length},{contexts.length},{contexts.length*242}"
