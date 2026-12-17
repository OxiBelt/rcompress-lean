import RCompress.Formats.Brotli.Segmentation.WholeWordFlags

namespace Experiments.MGCarriesStudy

open RCompress Brotli Brotli.Segment

open Brotli.Segment.Tile Brotli.Segment.Lane

def run : IO Unit := do
  IO.println "mode,incoming,length,words,layouts,comparisons,starts"
  for (op,k) in [Rewrite.ferment,.shift 0].zipIdx do
    for q in [:Segment.width op] do
      for n in [:32] do
        let mut seen := 0
        for seed in [:128] do
          let xs := (List.range n).map fun i => UInt8.ofNat (i*i*113+i*3+seed*29)
          let control := flags op q xs
          let a := Tile.mask .compact op q xs
          let b := Tile.mask .flat op q xs
          unless a == control && b == control do throw <| IO.userError "mark"
          seen := seen+control.count true
        IO.println s!"{k},{q},{n},128,2,256,{seen}"

end Experiments.MGCarriesStudy
