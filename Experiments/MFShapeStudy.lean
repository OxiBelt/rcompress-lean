import RCompress.Formats.Brotli.Segmentation.AllArrivals

namespace Experiments.MFShapeStudy

open RCompress Brotli Brotli.Segment

open Brotli.Segment.Tile Brotli.Segment.Lane

def run : IO Unit := do
  IO.println "operation,incoming,patterns,differentMasks,leaders,forced"
  let words := (List.range 625).map Tile.sample
  for (op,j) in [Rewrite.ferment,.shift 0,.shift 32768].zipIdx do
    for q in [:Segment.width op] do
      let mut seen := []
      let mut count := 0
      for data in words do
        let bits := Tile.masks data
        let marks := inside bits op q
        unless bits < 2^28 && marks == flags op q data &&
            marks.take (q+1) == List.replicate q false ++ [true] do
          throw <| IO.userError "mask"
        seen := marks::seen
        count := count+marks.count true
      IO.println s!"{j},{q},625,{seen.eraseDups.length},{count},{q+1}"

end Experiments.MFShapeStudy
