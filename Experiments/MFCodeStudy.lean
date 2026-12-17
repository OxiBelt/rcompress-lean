import RCompress.Formats.Brotli.Segmentation.FourOctetClass

namespace Experiments.MFCodeStudy

open RCompress Brotli Brotli.Segment

open Brotli.Segment.Tile Brotli.Segment.Lane

def run : IO Unit := do
  IO.println "highClass,codes,samples,differentPayload"
  for q in [:5] do
    let mut samples := 0
    let mut changes := 0
    for i in [125*q:125*(q+1)] do
      let xs := Tile.sample i
      unless xs.length == 4 && Tile.code xs == i do throw <| IO.userError "roundtrip"
      for j in [:4] do
        for x in [:256] do
          let ys := xs.set j (UInt8.ofNat x)
          let reduced := Tile.sample (Tile.code ys)
          unless ys.map Joint.tag == reduced.map Joint.tag do throw <| IO.userError "symbols"
          if ys != reduced then changes := changes+1
          samples := samples+1
    IO.println s!"{q},125,{samples},{changes}"

end Experiments.MFCodeStudy
