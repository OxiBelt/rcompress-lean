import RCompress.Formats.Zstd.Templates.Schedule.Robust.ExactExpansion

open RCompress Zstd Templates Templates.Schedule Templates.Schedule.Robust

def main : IO Unit := do
  IO.println "cuts,batches,blocks,plain,wire,gap,proved"
  for n in [:41] do
    let ps := Cycle.source n
    let q := Robust.stream 6 none ps
    let xs := ps.flatten.flatten
    let raw := wrap q.emitted
    let plain := 6+baseline (jobs ps.flatten)
    unless ps.length == n+1 && raw.length == plain+expansion n &&
        readSeriesFast (Group.profile .rfc) xs.length raw == some xs do
      throw <| IO.userError "expansion"
    IO.println s!"{n},{ps.length},{ps.flatten.length},{plain},{raw.length},{raw.length-plain},{expansion n}"
