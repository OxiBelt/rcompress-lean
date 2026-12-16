import RCompress.Formats.Zstd.Templates.Schedule.Robust.NestedLoss
import RCompress.Formats.Zstd.Templates.Schedule.Robust.DualLedger

open RCompress Zstd Templates Templates.Schedule Templates.Schedule.Robust

def main : IO Unit := do
  IO.println "jobs,initial,terminalRows,updates,positive,maximum,logMatches"
  for n in [0,1,2,3,6,8,17,53,91] do
    let js := jobs (((List.replicate 16 Nested.source).flatten).take n)
    for s in ([none,some 0,some 238,some 239] : List State) do
      let l := scan s js
      let raw := backward s js
      let f := (Schedule.loop raw).view
      let mut peakValue := 0
      let mut above := 0
      for t in states do
        let delta := relative l.view t
        unless l.view.best t == f.best t && delta == price f none raw-price f t raw do
          throw <| IO.userError "scan"
        peakValue := max peakValue delta
        if delta > 0 then above := above+1
      IO.println s!"{n},{(s.map Fin.val).getD 241},{l.rows.size},{l.count},{above},{peakValue},{states.length}"
