import RCompress.Formats.Zstd.Templates.Schedule.Robust.NestedLoss
import RCompress.Formats.Zstd.Templates.Schedule.Robust.MinimaxPath

open RCompress Zstd Templates Templates.Schedule Templates.Schedule.Robust

def main : IO Unit := do
  let inputs : List (List Bytes) :=
    [[],[Nested.left],[Nested.right],[Nested.both],[Nested.both,Nested.right],
      [Nested.intervalChunk 240 255 24],[spike 240,spike 0],[spike 0,spike 240]]
  IO.println "index,old,optimal,price,guarantee,observed,choice,marks"
  for (p,i) in inputs.zipIdx do
    let js := jobs p
    for s in ([none,some 238,some 239] : List State) do
      let ms := robust s js
      let n := paid s js
      let e := exitState s ms
      let cost := (Group.body (render s ms p.length p)).length
      let bound := allowance (benefit s js)
      let mut worst := 0
      for t in states do
        let next := [gate t]
        worst := max worst (cost+value e next-value s (js++next))
      unless n == cost && bound == worst && worst ≤ 14 do
        throw <| IO.userError "certificate"
      IO.println s!"{i},{(s.map Fin.val).getD 241},{value s js},{n},{bound},{worst},{(e.map Fin.val).getD 241},{ms.length}"
