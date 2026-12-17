import RCompress.Formats.Zlib.Preset.VisibleThreshold

namespace Experiments.NBRankStudy

open RCompress RCompress.LZ RCompress.Zlib RCompress.Zlib.Preset

open RCompress.Zlib.Preset.Signature

def run : IO Unit := do
  IO.println "tier,minimum,maximum,values,queries"
  for t in [1:11] do
    let xs := (List.range 32769).filter fun n => tier n == t
    let some first := xs.head? | throw <| IO.userError "empty tier"
    let some last := xs.getLast? | throw <| IO.userError "empty tier"
    unless xs.length == last-first+1 do throw <| IO.userError "interval"
    for n in xs do
      for need in Signature.levels do
        unless decide (need ≤ n) == decide (tier need ≤ t) do
          throw <| IO.userError "observation"
    IO.println s!"{t},{first},{last},{xs.length},{10*xs.length}"

end Experiments.NBRankStudy
