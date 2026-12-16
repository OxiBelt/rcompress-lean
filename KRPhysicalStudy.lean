import RCompress.Formats.Zstd.Templates.Schedule.Robust.NestedLoss
import RCompress.Formats.Zstd.Templates.Schedule.Robust.PhysicalRegret

open RCompress Zstd Templates Templates.Schedule Templates.Schedule.Robust

def main : IO Unit := do
  IO.println "prefix,suffix,committed,continuation,total,reference,loss,risk"
  for xs in [[],[costly],[Nested.both],[Nested.right],[spike 240],Nested.source] do
    let fixed := committed xs
    let old := installed xs
    for ys in [[costly],[Nested.both],[Nested.right],[spike 240],[[0,255]],Nested.source] do
      let m := decisionAt old (jobs ys)
      let suffix := render old m ys.length ys
      let actual := wrap (fixed++suffix)
      let best := Schedule.frame (xs++ys)
      let x := (Group.body fixed).length
      let y := (Group.body suffix).length
      let bound := (predict xs).risk
      unless respond xs ys == actual && actual.length == 6+x+y && y == value old (jobs ys) &&
          actual.length ≤ best.length+bound do throw <| IO.userError "physical"
      IO.println s!"{xs.length},{ys.length},{x},{y},{actual.length},{best.length},{actual.length-best.length},{bound}"
