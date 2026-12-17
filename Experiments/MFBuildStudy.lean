import RCompress.Formats.Brotli.Segmentation.HeaderLookup

namespace Experiments.MFBuildStudy

open RCompress Brotli Brotli.Segment

open Brotli.Segment.Tile Brotli.Segment.Lane

def run : IO Unit := do
  IO.println "key,originalBits,compact,bytes,readbacks"
  let mut seen := []
  for n in [:60] do
    let full := Tile.pattern n
    let some k := patterns[n]? | throw <| IO.userError "missing row"
    let short := k.toNat
    unless short < 4096 && !seen.contains short && Tile.decode short == full &&
        Tile.fetch n == some full do throw <| IO.userError "reconstruction"
    seen := short::seen
    IO.println s!"{n},{full},{short},{2*patterns.size},7"
  unless (Tile.fetch 60).isNone do throw <| IO.userError "limit"

end Experiments.MFBuildStudy
