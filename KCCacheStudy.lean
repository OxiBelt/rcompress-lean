import RCompress.Formats.Deflate.Coupled.CachedPortfolio

open RCompress Deflate Deflate.Coupled Deflate.Coupled.Nibble

def main : IO Unit := do
  IO.println "start,end,residual,compact,reachable,selected"
  let mut total := 0
  for a in List.finRange 242 do
    let count := (List.range' a.val 15).countP (fun i => decide (Band.Region i))
    let selected := (List.finRange 6).any (fun j => origin j.val == a)
    unless (count == 15) == decide (compact a) && (!selected || count == 15) do
      throw <| IO.userError "window"
    if compact a then total := total+1
    IO.println s!"{a.val},{a.val+14},{residual a},{decide (compact a)},{count},{selected}"
  unless total == 38 do throw <| IO.userError "origins"
