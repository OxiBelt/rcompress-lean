import RCompress.Formats.Deflate.Coupled.NibbleSeeds

open RCompress Deflate.Coupled.Nibble

def main : IO Unit := do
  for a in List.finRange 242 do
    unless Packed.build a == lead a do throw <| IO.userError "layout"
  unless Packed.image.size == 163 do throw <| IO.userError "capacity"
  IO.println "offset,section,byte"
  for (v,i) in Packed.image.toList.zipIdx do
    let tag := if i < 33 then "prefix" else if i < 103 then "line" else "point"
    IO.println s!"{i},{tag},{v.toNat}"
