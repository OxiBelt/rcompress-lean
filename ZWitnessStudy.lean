import RCompress.Formats.Zstd.Joint.EscapeWitness

open RCompress LZ Wave Zstd Zstd.Joined Stored Experiments.HeaderThreshold

def main : IO Unit := do
  IO.println "id,bits,literals,copies,payload,block,frame,issues_cap3,issues_cap5,issues_unbounded"
  let paths := LZ.enumerate Group.limits [] source
  unless paths.length == 71 do throw <| IO.userError "coverage"
  let mut smallest := 9999
  let mut winners := 0
  for (ts,k) in paths.zipIdx do
    let p := BitPath.score ts
    let size := (Stored.body ts).length
    let block := 3 + min (selectBlock true source).payload.length size
    let full := Direct.Period.cost 4 131071 ts
    let small := Direct.Period.cost 4 3 ts
    let mid := Direct.Period.cost 4 5 ts
    unless Gap.Witness.test ts && size ≥ 38 && full ≥ 10 &&
        LZ.decode Group.limits [] ts == some source do throw <| IO.userError "bounds"
    if p = 277 then winners := winners+1
    smallest := min smallest block
    let three := if Rebase.required ts ≤ 3 then toString small else ""
    let five := if Rebase.required ts ≤ 5 then toString mid else ""
    IO.println s!"{k},{p},{(Group.pool ts).length},{Joined.count ts},{size},{block},{block+6},{three},{five},{full}"
  unless winners == 1 && smallest == 41 do throw <| IO.userError "witness"
