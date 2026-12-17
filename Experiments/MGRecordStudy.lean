import RCompress.Formats.Brotli.Segmentation.StoredMasks

namespace Experiments.MGRecordStudy

open RCompress Brotli Brotli.Segment

open Brotli.Segment.Tile Brotli.Segment.Lane

def run : IO Unit := do
  IO.println "base,words,physicalBits,logicalBits,unused,distinct"
  for n in [:33] do
    let mut seen := []
    for i in [:256] do
      let word := (List.range n).map fun j => UInt8.ofNat (i*19+3*i*j+227*j)
      let a := snapshot .flat word
      let b := snapshot .compact word
      unless a == b && a.toNat < 2^(2*n) do throw <| IO.userError "encoding"
      for op in [Rewrite.ferment,.shift 0,.shift 32768,.shift 65535] do
        unless readMask a n op == flags op 0 word do throw <| IO.userError "mask"
      seen := a::seen
    IO.println s!"{n},256,64,{n*2},{64-2*n},{seen.eraseDups.length}"

end Experiments.MGRecordStudy
