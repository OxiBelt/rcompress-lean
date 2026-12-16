import RCompress.Formats.Deflate.Coupled.NibbleAffine

open RCompress Wire Deflate.Coupled.Nibble

def main : IO Unit := do
  IO.println "origin,prefix,tail,header_bytes,verified,wire_hex"
  let digits := "0123456789abcdef".toList.toArray
  for a in List.finRange 242 do
    let h := synth a
    let m := model a
    let hex := String.ofList (h.flatMap fun u =>
      [digits[u.toNat/16]?.getD '?',digits[u.toNat%16]?.getD '?'])
    unless h == lead a && unpack h == m.lead true do throw <| IO.userError "wire"
    IO.println s!"{a.val},{(tier a).shared},{(tier a).row},{h.length},true,{hex}"
