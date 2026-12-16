import RCompress.Formats.Zstd.Templates.Schedule.Robust.NestedLoss
import RCompress.Formats.Zstd.Templates.Schedule.Robust.RealContinuations
import RCompress.Formats.Zstd.Templates.Schedule.Robust.BoundaryCondition

open RCompress Zstd Templates Templates.Schedule Templates.Schedule.Robust

def main : IO Unit := do
  let rows := Nested.source ++ [spike 240,spike 0,spike 238]
  IO.println "blocks,trials,exits,finalUses,decisionChanges"
  for i in [:rows.length+1] do
    let js := jobs (rows.take i)
    let mut seen : List State := []
    let mut installs := 0
    let mut changes := 0
    for t in none::(List.finRange 241).map some do
      let extended := decisionAt none (js++[gate t])
      let ms := unpad extended
      let e := exitState none ms
      if !seen.contains e then seen := e::seen
      if ms.length < extended.length then installs := installs+1
      if ms != decisionAt none js then changes := changes+1
      unless (translate 1 ms) == extended.filter (fun m => m.remaining != 0) do
        throw <| IO.userError "removed"
    IO.println s!"{i},242,{seen.length},{installs},{changes}"
