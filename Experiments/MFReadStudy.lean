import RCompress.Formats.Brotli.Segmentation.TileReadback

namespace Experiments.MFReadStudy

open RCompress Brotli Brotli.Segment

open Brotli.Segment.Tile Brotli.Segment.Lane

def run : IO Unit := do
  IO.println "code,exit,interior,packedFlags,pairedExit,checks"
  for c in [:625] do
    let t := make c
    let xs := Tile.sample c
    let mut count := 0
    for op in [Rewrite.ferment,.shift 0,.shift 65535] do
      unless t.transfer op == Segment.summary op xs do throw <| IO.userError "exit"
      for q in [:Segment.width op] do
        unless t.flags op q == flags op q xs do throw <| IO.userError "marks"
        count := count+1
    unless t.outgoing.toNat < 235 && t.internal.toNat < 60 do throw <| IO.userError "bytes"
    IO.println s!"{c},{t.outgoing.toNat},{t.internal.toNat},{t.starts},{t.ends},{count}"

end Experiments.MFReadStudy
