import RCompress.Formats.Zstd.Templates.Schedule.Robust.NestedLoss
import RCompress.Formats.Zstd.Templates.Schedule.Robust.NoPenalty

open RCompress Zstd Templates Templates.Schedule Templates.Schedule.Robust

def main : IO Unit := do
  let opts := [Nested.left,Nested.right,Nested.both,costly,midpoint,spike 240,spike 0]
  IO.println "left,right,extra,minimum,price,risk,unlimited"
  for (a,i) in opts.zipIdx do
    for (b,j) in opts.zipIdx do
      let js := jobs [a,b]
      let pairs := outcomes none js
      let base := value none js
      for budget in [0,1,2,3,4,5,6,14] do
        let q := constrained none js budget
        let choices := pairs.filter fun z => decide (z.2 ≤ base+budget)
        let oracle := (choices.map (regret pairs)).min?
        unless oracle == some q.risk && q.cost ≤ base+budget do throw <| IO.userError "cap"
        let full := (decideBatch none js).risk
        IO.println s!"{i},{j},{budget},{base},{q.cost},{q.risk},{full}"
