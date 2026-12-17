import RCompress.Formats.Brotli.Segmentation.ShortPrefixCost

namespace Experiments.MGWorkStudy

open RCompress Brotli Brotli.Segment

open Brotli.Segment.Tile Brotli.Segment.Lane

def run : IO Unit := do
  IO.println "bytes,tiles,byteMerges,tileMerges,byteDigits,tileDigits,byteStages,tileStages,compactReads,flatReads"
  for n in [:257] do
    let blocks := chunks (List.replicate n 192)
    let bytes := Tile.cost n
    let c := Tile.cost blocks.length
    unless c.stages == bytes.stages-4 && c.merges ≤ bytes.merges &&
        c.digits == blocks.length-1 do throw <| IO.userError "cost"
    IO.println s!"{n},{blocks.length},{bytes.merges},{c.merges},{bytes.digits},{c.digits},{bytes.stages},{c.stages},{3*blocks.length},{blocks.length}"

end Experiments.MGWorkStudy
