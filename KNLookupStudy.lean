import RCompress.Formats.Deflate.Coupled.NibbleCache

open RCompress Deflate.Coupled.Nibble

def main : IO Unit := do
  IO.println "tier,windows,meta_bits,shared,tail,full,projected"
  let mut total := 0
  let mut saved := 0
  for (t,i) in palette.zipIdx do
    let origins := (List.finRange 242).filter (fun a => decide (tier a = t))
    let mut plain := 0
    let mut split := t.bank.length
    for a in origins do
      unless t.bank ++ tail a == lead a do throw <| IO.userError "projection"
      plain := plain+(lead a).length
      split := split+(tail a).length
    total := total+plain
    saved := saved+split
    IO.println s!"{i},{origins.length},{t.metaBits.length},{t.shared},{t.row},{plain},{split}"
  unless total == 3030 && saved == 1439 do throw <| IO.userError "space"
