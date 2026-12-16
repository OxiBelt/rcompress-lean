import RCompress.Formats.Zstd.Templates.Schedule.Robust.NestedLoss
import RCompress.Formats.Zstd.Templates.Schedule.Robust.AccumulatedRisk

open RCompress Zstd Templates Templates.Schedule Templates.Schedule.Robust

def main : IO Unit := do
  IO.println "workload,horizon,cap,blocks,minimum,price,gap,risk,coarse"
  let words := [Nested.source, [spike 240],[costly],[Nested.right,Nested.both],
    [spike 0,spike 240], [Nested.left,spike 1,spike 0,costly],
    [[0,255],[],List.replicate 45 55]]
  for (word,i) in words.zipIdx do
    let chunks := (List.replicate 17 word).flatten
    let best := value none (jobs chunks)
    for h in [1,2,3,4,7,12,32,66,128] do
      let groups := divide h chunks
      for b in [0,3,6] do
        let p := Robust.stream b none groups
        let coarse := 14*(groups.length-1)
        unless best ≤ p.cost && p.cost ≤ best+p.risk && p.risk ≤ coarse do
          throw <| IO.userError "sum"
        IO.println s!"{i},{h},{b},{chunks.length},{best},{p.cost},{p.cost-best},{p.risk},{coarse}"
