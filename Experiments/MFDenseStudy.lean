import RCompress.Formats.Brotli.Segmentation.TransferAddresses

namespace Experiments.MFDenseStudy

open RCompress Brotli Brotli.Segment

open Brotli.Segment.Tile Brotli.Segment.Lane

def run : IO Unit := do
  IO.println "tag,inputs,entries,reads,storedBytes"
  let mut used := Array.replicate 235 0
  for i in [:625] do
    let some k := Tile.codes[i]? | throw <| IO.userError "ordinal"
    let some r := Tile.lookupExit i | throw <| IO.userError "exit"
    unless k.toNat < 235 && r == Joint.paired (Tile.sample i) do
      throw <| IO.userError "transition"
    used := used.modify k.toNat (·+1)
  unless (Tile.lookupExit 625).isNone && used.toList.all (· > 0) do
    throw <| IO.userError "domain"
  for (count,i) in used.toList.zipIdx do
    IO.println s!"{i},{count},235,{2*count},{Tile.codes.size+2*exits.size}"

end Experiments.MFDenseStudy
