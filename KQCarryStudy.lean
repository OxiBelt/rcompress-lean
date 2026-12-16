import RCompress.Formats.Zstd.Templates.Schedule.BudgetFrame

open RCompress Zstd Templates Templates.Schedule

def main : IO Unit := do
  IO.println "source,width,horizon,blocks,optimal,buffered,priceCap,plain"
  for n in [0,1,2,17,29,38,39,1024] do
    let xs := (List.range 1025).map fun i => UInt8.ofNat ((i/73%2)*240+i%16)
    let chunks := pieces n xs
    let target := (Schedule.encode n xs).length
    for h in [0,1,2,3,7,32,513] do
      let raw := buffered h n xs
      let cap := 14*(Group.turns xs (Group.width n)/max h 1)
      let lim := 6+baseline (jobs chunks)
      unless target ≤ raw.length && raw.length ≤ target+cap && raw.length ≤ lim &&
          readSeriesFast (Group.profile .rfc) xs.length raw == some xs &&
          (Zstd.decode (Group.profile .inclusive) (xs.length-1) raw).isNone do
        throw <| IO.userError "buffer"
      IO.println s!"{xs.length},{n},{h},{chunks.length},{target},{raw.length},{cap},{lim}"
