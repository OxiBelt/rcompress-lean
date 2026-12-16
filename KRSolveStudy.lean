import RCompress.Formats.Zstd.Templates.Schedule.Robust.NestedLoss
import RCompress.Formats.Zstd.Templates.Schedule.Robust.RobustSolve

open RCompress Zstd Templates Templates.Schedule Templates.Schedule.Robust

def main : IO Unit := do
  IO.println "jobs,profiles,nontrivial,positiveRisk,highest,marks,maxExtra"
  let opts : List Bytes := [Nested.left,Nested.raw,Nested.both,Nested.right,costly,spike 0,spike 48]
  for count in [0,1,2,3,4,7,16,33,71,127] do
    let mut extra := 0
    let mut positive := 0
    let mut peakValue := 0
    let mut worst := 0
    let mut used := 0
    for i in [:48] do
      let xs := (List.range count).map fun j => opts[(j*j+i*j+i/3+j/2)%7]!
      let js := jobs xs
      let s := if i%2 == 0 then none else some (asOrigin ((i*13)%241))
      let a := decideBatch s js
      let bs := render s a.marks count xs
      let best := value s js
      unless a.cost == (Group.body bs).length && best ≤ a.cost && a.cost ≤ best+6 &&
          a.risk ≤ 14 && a.marks.length ≤ count do throw <| IO.userError "result"
      if a.cost > best then extra := extra+1
      if a.risk > 0 then positive := positive+1
      peakValue := max peakValue a.risk
      worst := max worst (a.cost-best)
      used := used+a.marks.length
    IO.println s!"{count},48,{extra},{positive},{peakValue},{used},{worst}"
