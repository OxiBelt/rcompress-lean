import RCompress.Formats.Brotli.Segmentation.SortedTileKeys

namespace Experiments.MFSortStudy

open RCompress Brotli Brotli.Segment

open Brotli.Segment.Tile Brotli.Segment.Lane

def run : IO Unit := do
  IO.println "projection,terms,unique,repeated,reverse"
  for (list,i) in [samples.map Joint.paired,samples.map Tile.masks,
      samples.map (fun x => Joint.paired x*2^28 + Tile.masks x)].zipIdx do
    let initial := list.eraseDups
    let sorted := Tile.distinct list
    let other := Tile.distinct list.reverse
    unless initial.length == sorted.length && initial.all sorted.contains && sorted == other do
      throw <| IO.userError "sets"
    IO.println s!"{i},{list.length},{sorted.length},{list.length-sorted.length},{sorted == other}"

end Experiments.MFSortStudy
