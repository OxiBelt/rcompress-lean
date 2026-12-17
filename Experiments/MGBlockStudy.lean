import RCompress.Formats.Brotli.Segmentation.PaddedQuartets

namespace Experiments.MGBlockStudy

open RCompress Brotli Brotli.Segment

open Brotli.Segment.Tile Brotli.Segment.Lane

def run : IO Unit := do
  IO.println "op,size,tiles,padding,cases,flagMismatch,changedIfPadded"
  for (op,k) in [Rewrite.ferment,.shift 1,.shift 64,.shift 32768].zipIdx do
    for n in [:32] do
      let mut bad := 0
      for seed in [:256] do
        let xs := (List.range n).map fun i => UInt8.ofNat (seed+i*i*37+i*71)
        let cs := chunks xs
        let full := cs.flatten
        unless cs.length == (n+3)/4 && full.take n == xs &&
            (flags op 0 full).take n == flags op 0 xs do throw <| IO.userError "shape"
        if (applyUnits op true full).take n != applyUnits op true xs then bad := bad+1
      IO.println s!"{k},{n},{(n+3)/4},{(n+3)/4*4-n},256,0,{bad}"

end Experiments.MGBlockStudy
