import RCompress.Formats.Zstd.Templates.Schedule.Robust.NestedLoss
import RCompress.Formats.Zstd.Templates.Schedule.Robust.PlainCeiling

open RCompress Zstd Templates Templates.Schedule Templates.Schedule.Robust

def main : IO Unit := do
  let resetter := [Nested.intervalChunk 0 15 21,Nested.intervalChunk 188 203 36]
  let up := [Nested.intervalChunk 240 255 30]
  IO.println "pairs,batches,budget,plain,paid,excess,limit"
  for n in [0,1,2,3,5,8,13,21,34] do
    let packets := [costly] :: ((List.replicate n [resetter,up]).flatten ++ [[[]]])
    let plain := baseline (jobs packets.flatten)
    for b in [0,1,2,3,4,5,6,7,25] do
      let q := Robust.stream b none packets
      let cap := (packets.length-1)*min b 6
      unless q.cost ≤ plain+cap && (b < 6 || q.cost == plain+6+3*n) do
        throw <| IO.userError "plain"
      IO.println s!"{n},{packets.length},{b},{plain},{q.cost},{q.cost-plain},{cap}"
