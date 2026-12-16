import RCompress.Formats.Deflate.Coupled.NibbleClass

open RCompress Deflate.Coupled.Nibble Deflate.Coupled.Nibble.Probe

def main : IO Unit := do
  IO.println "origin,left,middle,right,probes,side"
  for a in List.finRange 242 do
    let h := Packed.direct a
    let x := atByte h 7
    let y := atByte h 8
    let z := atByte h 9
    let one := (immediate y).isSome
    let side := if one then "-" else if right y then "right" else "left"
    unless fixed (h++[0,1]) == a.val do throw <| IO.userError "lookup"
    IO.println s!"{a.val},{x},{y},{z},{if one then 1 else 2},{side}"
