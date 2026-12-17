import RCompress.Formats.Zlib.Preset.DemandCode

namespace Experiments.NBWindowStudy

open RCompress RCompress.LZ RCompress.Zlib RCompress.Zlib.Preset

open RCompress.Zlib.Preset.Signature

def run : IO Unit := do
  IO.println "cinfo,window,rawBudget,outputBudget,visible,demand"
  for info in [:8] do
    let w := 2^(8+info)
    for b in [0,1,2,3,4,5,6,65535] do
      for k in [0,1,2,3,258,32768] do
        let n := Preset.need w b k
        let q := Signature.demand info b k
        let ref := if b < 2 then 0 else tier n
        unless Signature.levels.contains n && q == ref do throw <| IO.userError "tier"
        IO.println s!"{info},{w},{b},{k},{n},{q}"

end Experiments.NBWindowStudy
