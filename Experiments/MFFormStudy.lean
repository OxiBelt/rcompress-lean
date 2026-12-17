import RCompress.Formats.Brotli.Segmentation.CompactQueries

namespace Experiments.MFFormStudy

open RCompress Brotli Brotli.Segment

open Brotli.Segment.Tile Brotli.Segment.Lane

def run : IO Unit := do
  IO.println "layout,patterns,bytes,logicalReads,comparisons,largest"
  for (layout,id) in [Tile.Layout.compact,.flat].zipIdx do
    let mut high := 0
    let mut comparisons := 0
    for k in [:625] do
      let row := Tile.read layout k
      let xs := Tile.sample k
      unless row == Tile.record k && row.pack < 2^25 do throw <| IO.userError "payload"
      high := max high row.pack
      for op in [Rewrite.ferment,.shift 0] do
        unless row.transition op == Segment.summary op xs do throw <| IO.userError "jump"
        for i in [:Segment.width op] do
          unless row.inner op i == flags op i xs do throw <| IO.userError "mask"
          comparisons := comparisons+1
    let reads := if layout == .compact then 3 else 1
    IO.println s!"{id},625,{layout.bytes},{reads*625},{comparisons},{high}"

end Experiments.MFFormStudy
