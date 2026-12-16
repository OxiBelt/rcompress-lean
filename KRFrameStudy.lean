import RCompress.Formats.Zstd.Templates.Schedule.Robust.NestedLoss
import RCompress.Formats.Zstd.Templates.Schedule.Robust.RobustFrame

open RCompress Zstd Templates Templates.Schedule Templates.Schedule.Robust

def main : IO Unit := do
  IO.println "committed,remaining,wire,allKnown,loss,charge,upper"
  let samples := [[],[costly],[Nested.both],[Nested.both,Nested.right],Nested.source,[spike 240]]
  for xs in samples do
    for ys in samples ++ [[spike 0],[Nested.right],[Nested.left]] do
      let chunks := xs++ys
      if chunks.isEmpty then continue
      let input := chunks.flatten
      let v := respond xs ys
      let opt := (Schedule.frame chunks).length
      let quote := predict xs
      unless opt ≤ v.length && v.length ≤ opt+quote.risk &&
          readSeriesFast (Group.profile .rfc) input.length v == some input do
        throw <| IO.userError "response"
      IO.println s!"{xs.length},{ys.length},{v.length},{opt},{v.length-opt},{quote.cost},{quote.risk}"
