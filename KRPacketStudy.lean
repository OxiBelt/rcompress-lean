import RCompress.Formats.Zstd.Templates.Schedule.Robust.NestedLoss
import RCompress.Formats.Zstd.Templates.Schedule.Robust.LocalCommit

open RCompress Zstd Templates Templates.Schedule Templates.Schedule.Robust

def main : IO Unit := do
  IO.println "id,cap,final,base,actual,risk,blocks,terminal,exit"
  let opts := [[costly],[midpoint],[Nested.left],[Nested.both],[Nested.right],[spike 0],
    [spike 240],[spike 240,spike 1],Nested.source]
  for (parts,k) in opts.zipIdx do
    for b in [0,2,5,6] do
      let raw := value none (jobs parts)
      for last in [true,false] do
        let p := send none parts b last
        let flags := (p.emitted.filter Block.last).length
        unless p.cost == (Group.body p.emitted).length && raw ≤ p.cost && p.cost ≤ raw+min b 6 &&
            p.emitted.length == parts.length && flags == (if last then 1 else 0) &&
            (!last || (p.cost == raw && p.risk == 0)) do throw <| IO.userError "final"
        IO.println s!"{k},{b},{last},{raw},{p.cost},{p.risk},{p.emitted.length},{flags},{(p.state.map Fin.val).getD 241}"
