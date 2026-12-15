import RCompress.Formats.Container.AllSizes

open RCompress RCompress.Container RCompress.Container.Placement
open RCompress.Container.Placement.Batch RCompress.Container.Placement.Batch.Gaps

def main : IO Unit := do
  IO.println "workload,chunks,entries,cuts,admitted,least_span,greatest_span,tests,limit"
  for (name,ps) in groups do
    let estimates := spans ps
    let m := (Builder.dir ps).entries.length
    let total := comparisons ps
    let bound := 33*m+ps.length+34
    unless valid (Builder.dir ps) && estimates.length == ps.length+1 &&
        total ≤ bound && (get ps (ps.length+1)).isNone do throw <| IO.userError "bounds"
    let mut previous := 0
    let mut passed := 0
    for i in [0:estimates.length] do
      let some x := estimates[i]? | throw <| IO.userError "index"
      let s := gap ps i
      let direct := s.emit {}
      unless x == solve s.template && x ≥ previous && candidate {} ps i x == direct &&
          emitAt {} ps i == direct do throw <| IO.userError s!"choice {name}/{i}"
      if let some raw := direct then
        let some file := inspect {} raw | throw <| IO.userError "structure"
        unless file.size == raw.length do throw <| IO.userError "cursor"
        passed := passed+1
      previous := x
    IO.println s!"{name},{ps.length},{m},{estimates.length},{passed},{estimates.headD 0},{previous},{total},{bound}"
