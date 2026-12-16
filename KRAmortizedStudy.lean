import RCompress.Formats.Zstd.Templates.Schedule.Robust.NestedLoss
import RCompress.Formats.Zstd.Templates.Schedule.Robust.AmortizedExpansion

open RCompress Zstd Templates Templates.Schedule Templates.Schedule.Robust

def main : IO Unit := do
  IO.println "cuts,alternating,plain,individualCap,totalCap,zeroCost"
  let down := [Nested.intervalChunk 0 15 21,Nested.intervalChunk 188 203 36]
  let up := [Nested.intervalChunk 240 255 30]
  for n in [:73] do
    let ps := if n == 0 then [[costly]] else [costly]::
      ((List.replicate ((n-1)/2) [down,up]).flatten ++ List.replicate ((n-1)%2+1) [[]])
    let high := (Robust.stream 6 none ps).cost
    let neutral := (Robust.stream 0 none ps).cost
    let plain := baseline (jobs ps.flatten)
    unless ps.length == n+1 && high == plain+expansion n && neutral ≤ plain do
      throw <| IO.userError "amortized"
    IO.println s!"{n},{high},{plain},{n*6},{expansion n},{neutral}"
