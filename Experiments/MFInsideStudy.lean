import RCompress.Formats.Brotli.Segmentation.MaskAddresses

namespace Experiments.MFInsideStudy

open RCompress Brotli Brotli.Segment

open Brotli.Segment.Tile Brotli.Segment.Lane

def run : IO Unit := do
  IO.println "maskKey,representative,packedMask,patterns,readbacks"
  let all := (List.range 625).map Tile.address
  let mut seen := []
  for i in [:60] do
    let mask := Tile.pattern i
    let sample := Tile.sample (Tile.source i)
    unless Tile.address (Tile.source i) == i && !seen.contains mask do
      throw <| IO.userError "distinct"
    seen := mask::seen
    for op in [Rewrite.ferment,.shift 0] do
      for q in [:Segment.width op] do
        unless inside mask op q == flags op q sample do
          throw <| IO.userError "recovery"
    IO.println s!"{i},{Tile.source i},{mask},{all.count i},7"

end Experiments.MFInsideStudy
