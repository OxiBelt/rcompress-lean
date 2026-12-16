import RCompress.Formats.Deflate.Coupled.NibbleIndex

open RCompress Deflate.Coupled.Nibble Deflate.Coupled.Nibble.Probe

def main : IO Unit := do
  IO.println "left_origin,right_origin,only_difference,left_value,right_value"
  for (a,b,n) in ([(11,12,7),(11,19,8),(149,153,9),(150,151,8),(150,154,9)] :
      List (Window × Window × Index)) do
    let diff := (List.finRange 11).filter (fun i => observe a i != observe b i)
    unless diff == [n] do throw <| IO.userError "collision"
    IO.println s!"{a.val},{b.val},{n.val},{observe a n},{observe b n}"
