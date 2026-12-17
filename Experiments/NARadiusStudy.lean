import RCompress.Formats.Zlib.Preset.ProbeThreshold

namespace Experiments.NARadiusStudy

open RCompress RCompress.LZ RCompress.Zlib RCompress.Zlib.Preset

def run : IO Unit := do
  IO.println "bytes,window,reachable,lastSize,nextSize,checked"
  let widths := (Array.range 32768).map fun i => (Preset.probe i).length
  for cap in [:7] do
    for info in [:8] do
      let w := 2^(8+info)
      let ys := (List.range w).filter fun i => widths[i]?.getD 10 ≤ cap
      let n := Preset.reach w cap
      unless ys == List.range n do throw <| IO.userError "address set"
      let last := if n > 0 then widths[n-1]?.getD 0 else 0
      let after := if n < w then widths[n]?.getD 0 else 0
      IO.println s!"{cap},{w},{n},{last},{after},{w}"

end Experiments.NARadiusStudy
