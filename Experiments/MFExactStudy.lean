import RCompress.Formats.Brotli.Segmentation.TileCardinalities

namespace Experiments.MFExactStudy

open RCompress Brotli Brotli.Segment

open Brotli.Segment.Tile Brotli.Segment.Lane

def run : IO Unit := do
  IO.println "field,expected,observed,one,two,threeOrMore,largest"
  for (key,i) in [Joint.paired,Tile.masks,fingerprint].zipIdx do
    let book := values key
    let measurements := samples.map key
    let weights := book.map measurements.count
    let expected := [235,60,593][i]!
    unless book.length == expected && book.length == (Tile.sorted key).length &&
      weights.sum == 625 do throw <| IO.userError "census"
    let many := weights.filter fun k => k > 2
    IO.println s!"{i},{expected},{book.length},{weights.count 1},{weights.count 2},{many.length},{weights.max?.getD 0}"

end Experiments.MFExactStudy
