import RCompress.Formats.Brotli.Segmentation.UniqueCardinalities

namespace Experiments.MFLowerStudy

open RCompress Brotli Brotli.Segment

open Brotli.Segment.Tile Brotli.Segment.Lane

def run : IO Unit := do
  IO.println "field,states,bits,capacity,spare,truncated,colliding"
  for (key,b,id) in [(Joint.paired,8,0),(Tile.masks,6,1),(fingerprint,10,2)] do
    let book := values key
    let mut seen := Array.replicate (2^(b-1)) false
    let mut collide := 0
    for v in book do
      let index := Joint.index book b v
      let short := index.val%seen.size
      if seen[short]! then collide := collide+1
      seen := seen.set! short true
      unless Joint.fetch book index == v do throw <| IO.userError "entry"
    unless collide == book.length-2^(b-1) do throw <| IO.userError "width"
    IO.println s!"{id},{book.length},{b},{2^b},{2^b-book.length},{seen.size},{collide}"

end Experiments.MFLowerStudy
