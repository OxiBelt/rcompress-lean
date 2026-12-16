import RCompress.Formats.Zstd.Templates.Schedule.Robust.NestedLoss
import RCompress.Formats.Zstd.Templates.Schedule.Robust.RealizedMaximum

open RCompress Zstd Templates Templates.Schedule Templates.Schedule.Robust

def main : IO Unit := do
  IO.println "size,installed,premium,risk,observed,attaining,firstBytes"
  let inputs : List (List Bytes) := [[],[costly],[spike 240],[Nested.left],
    [Nested.both],[Nested.both,Nested.right],[Nested.right,Nested.both],
    [spike 0,spike 240],[costly,spike 1],Nested.source]
  for xs in inputs do
    let e := installed xs
    let q := predict xs
    let mut worst := 0
    let mut hits := 0
    let mut first := 0
    for t in states do
      let a := probe t
      let loss := (respond xs [a]).length-(Schedule.frame (xs++[a])).length
      worst := max worst loss
      if loss == q.risk then
        if hits == 0 then first := a.length
        hits := hits+1
    unless hits > 0 && worst == q.risk && first ≤ 38 do throw <| IO.userError "not attained"
    IO.println s!"{xs.length},{(e.map Fin.val).getD 241},{q.cost-value none (jobs xs)},{q.risk},{worst},{hits},{first}"
