import RCompress.Formats.Brotli.Segmentation.SafeTail

namespace Experiments.MGMaskedStudy

open RCompress Brotli Brotli.Segment

open Brotli.Segment.Tile Brotli.Segment.Lane

def run : IO Unit := do
  IO.println "operation,mode,bytes,words,layouts,outputs,changes"
  let ops := [Rewrite.ferment,.shift 1,.shift 64,.shift 32767,.shift 32768,.shift 65535]
  for (op,i) in ops.zipIdx do
    for mode in [false,true] do
      for n in [:32] do
        let mut changes := 0
        for seed in [:64] do
          let xs := (List.range n).map fun j => UInt8.ofNat (seed*211+j*163+seed*j*j)
          let control := applyUnits op mode xs
          for layout in [Tile.Layout.compact,.flat] do
            unless Tile.tiled layout op mode xs == control && Tile.hybrid layout op mode xs == control do
              throw <| IO.userError "tail"
          if control != xs then changes := changes+1
        IO.println s!"{i},{mode},{n},64,2,256,{changes}"

end Experiments.MGMaskedStudy
