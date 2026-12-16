import RCompress.Formats.Deflate.Coupled.NibbleDelta

open RCompress Wire Deflate.Coupled.Nibble

def main : IO Unit := do
  IO.println "origin,range,width,observed,projected,step"
  let mut fallback := 0
  for a in List.finRange 242 do
    let u := value (unpack (tail a))
    let x := suffixWord a.val
    let someId := which a.val
    let r := someId.map (fun j => toString j.val) |>.getD "-"
    let d := someId.map (fun j => (line j).step) |>.getD 0
    if someId.isNone then fallback := fallback+1
    unless u == x do throw <| IO.userError s!"delta {a.val}"
    IO.println s!"{a.val},{r},{(tier a).row},{u},{x},{d}"
  unless fallback == 10 do throw <| IO.userError "singletons"
