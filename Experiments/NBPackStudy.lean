import RCompress.Formats.Zlib.Preset.DecisionNibbles

namespace Experiments.NBPackStudy

open RCompress RCompress.LZ RCompress.Zlib RCompress.Zlib.Preset

open RCompress.Zlib.Preset.Signature

def run : IO Unit := do
  IO.println "upper,bytes,accepted,rejected,queries"
  for y in [:16] do
    let mut hits := 0
    let mut probes := 0
    for x in [:16] do
      let w := UInt8.ofNat (16*y+x)
      match Signature.unpack w with
      | none => unless x ≥ 11 || y ≥ 11 do throw <| IO.userError "missing"
      | some (a,b) =>
        unless a.val == x && b.val == y && Signature.pack a b == w do
          throw <| IO.userError "roundtrip"
        hits := hits+1
        for i in List.finRange 11 do
          let q := Signature.query i
          unless lookupCode a q == decide (i.val ≤ x) && lookupCode b q == decide (i.val ≤ y) do
            throw <| IO.userError "answer"
          probes := probes+2
    IO.println s!"{y},{16},{hits},{16-hits},{probes}"

end Experiments.NBPackStudy
