import RCompress.Formats.Zstd.Templates.Schedule.Robust.ActiveExits

open RCompress Zstd Templates Templates.Schedule Templates.Schedule.Robust

def main : IO Unit := do
  IO.println "length,old,edits,checks,unique,positive,extraRows"
  for n in [0,1,2,3,7,15,16,31,63,99] do
    let xs := (List.range n).map fun i =>
      (List.range (19+i%35)).map (fun j => UInt8.ofNat ((i/2*7)%211+j%((i%16)+2)))
    let js := jobs xs
    for s in ([none,some 0,some 197,some 240] : List State) do
      let entries := pool s js
      let f := relative (run s js).view
      let pos := states.filter (fun t => decide (0 < f t))
      unless pos.all entries.contains && entries.length == work js+1 &&
          entries.length ≤ 1+16*n do throw <| IO.userError "support"
      IO.println s!"{n},{(s.map Fin.val).getD 241},{work js},{entries.length},{entries.eraseDups.length},{pos.length},{entries.length-242}"
