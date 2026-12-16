import RCompress.Formats.Deflate.Coupled.NibbleDecision

open RCompress Deflate.Coupled.Nibble Deflate.Coupled.Nibble.Probe

def main : IO Unit := do
  IO.println "origin,depth,second,valid_suffixes"
  for a in List.finRange 242 do
    let h := Packed.direct a
    let d := adaptive.node a
    for suffix in ([[],[1],[9,8,7],[255,0,17,31]] : List Bytes) do
      unless adaptive.read (h++suffix) == a.val do throw <| IO.userError "decision"
    let pos := match d with | .done _ => "-" | .next i _ => toString i.val
    IO.println s!"{a.val},{d.price},{pos},4"
