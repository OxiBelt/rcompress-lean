import RCompress.Formats.Zlib.Preset.GroupAgreement

namespace Experiments.NBScanStudy

open RCompress RCompress.LZ RCompress.Zlib RCompress.Zlib.Preset

open RCompress.Zlib.Preset.Signature

def run : IO Unit := do
  IO.println "case,entries,linear,unorderedPairs,tier,oracle,fullWindows"
  for i in [0:8] do
    let t : Bytes := List.replicate (if i < 3 then i*8 else 2^(i+4)) 77
    let d := Preset.a t
    let e := Preset.z t
    for n in [1,2,3,4,8,16,32] do
      let ds := (List.range n).map fun j => if j%3 == 1 then e else d
      let z := Group.scan d ds.tail
      let mut oracle := 10
      for (x,j) in ds.zipIdx do
        for y in ds.drop (j+1) do oracle := min oracle (Signature.tag x y)
      unless z.code == oracle && z.representative == d do throw <| IO.userError "agreement"
      let full := (List.range 8).countP fun info => decide (info+3 ≤ z.code)
      IO.println s!"{i},{n},{n-1},{n*(n-1)/2},{z.code},{oracle},{full}"

end Experiments.NBScanStudy
