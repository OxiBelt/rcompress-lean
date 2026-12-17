import RCompress.Formats.Brotli.Segmentation.ClippedRequests

namespace Experiments.MFMarkStudy

open RCompress Brotli Brotli.Segment

open Brotli.Segment.Tile Brotli.Segment.Lane

def run : IO Unit := do
  IO.println "prefix,address,finalAlternatives,distinctMasks,distinctExits"
  for i in [:125] do
    let ids := (List.range 5).map fun j => i+125*j
    let words := ids.map Tile.sample
    let masks := (words.map Tile.masks).eraseDups
    let exits := (words.map Joint.paired).eraseDups
    unless masks.length == 1 && ids.all (fun j => Tile.address j == Tile.address i) &&
        Tile.address i < 60 do throw <| IO.userError "prefix"
    IO.println s!"{i},{Tile.address i},{ids.length},{masks.length},{exits.length}"

end Experiments.MFMarkStudy
