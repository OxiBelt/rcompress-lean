import RCompress.Formats.Zlib.Preset.SignatureMinimum

namespace Experiments.NBMinimumStudy

open RCompress RCompress.LZ RCompress.Zlib RCompress.Zlib.Preset

open RCompress.Zlib.Preset.Signature

def run : IO Unit := do
  IO.println "states,bits,pairs,collisions,disagreements,exact"
  for cap in [1:18] do
    let mut failed := 0
    let mut collisions := 0
    for i in List.finRange 11 do
      for j in List.finRange 11 do
        if i.val ≥ j.val || i.val % cap != j.val % cap then continue
        collisions := collisions+1
        for q in List.finRange 11 do
          let arg := Signature.query q
          if lookupCode i.val arg != lookupCode j.val arg then failed := failed+1
    unless (failed == 0) == decide (cap ≥ 11) do throw <| IO.userError "quotient"
    IO.println s!"{cap},{if cap == 1 then 0 else (cap-1).log2+1},{55},{collisions},{failed},{failed == 0}"

end Experiments.NBMinimumStudy
