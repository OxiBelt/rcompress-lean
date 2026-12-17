import RCompress.Formats.Brotli.Segmentation.ReadMinimum

namespace Experiments.MEMinStudy

open RCompress Brotli Brotli.Segment

open Brotli.Segment.Lane

open Brotli.Segment.Lane.Pieces

def run : IO Unit := do
  IO.println "mode,bytes,words,visits,maximumGap,leaders"
  for (op,k) in [Rewrite.ferment,.shift 1,.shift 32768].zipIdx do
    for n in [:32] do
      let mut total := 0
      let mut leaders := 0
      let mut gap := 0
      for seed in [:128] do
        let xs := (List.range n).map fun i => UInt8.ofNat (i*37+seed*197+i*i*seed)
        let raw := Pieces.trace op true true xs
        let indices := List.range n
        unless raw == indices do throw <| IO.userError "partition"
        total := total+raw.length
        leaders := leaders+(flags op 0 xs).count true
        gap := max gap (Lane.reads op xs-raw.length)
      IO.println s!"{k},{n},128,{total},{gap},{leaders}"

end Experiments.MEMinStudy
