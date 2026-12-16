import RCompress.Formats.Zstd.Templates.Schedule.Robust.NestedLoss

open RCompress Zstd Templates Templates.Schedule Templates.Schedule.Robust

def main : IO Unit := do
  IO.println "first,next,horizon,blocks,total,global,loss"
  for k in [3,20,50,122,188,239] do
    let a := Nested.intervalChunk k (k+15) 39
    let b := Nested.intervalChunk k (k+14) 39
    let t := Nested.intervalChunk (k-1) (k+14) 38
    let input := [a,Nested.raw,b,t,a,Nested.raw]
    let xs := input.flatten
    let whole := (Schedule.frame input).length
    for h in [1:7] do
      let v := planned h input
      unless readSeriesFast (Group.profile .rfc) xs.length v == some xs && whole ≤ v.length do
        throw <| IO.userError "frame"
      if k == 239 then
        unless v.length == (if h == 2 || h == 4 then 166 else 152) do
          throw <| IO.userError "nested"
      IO.println s!"{k},{k-1},{h},{input.length},{v.length},{whole},{v.length-whole}"
