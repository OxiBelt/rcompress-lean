import RCompress.Formats.Brotli.Segmentation.ExactTraceSet

namespace Experiments.MBReachStudy

open RCompress Brotli Brotli.Segment

def run : IO Unit := do
  IO.println "radix,bytes,exact,cumulative,layerMask,unionMask"
  for d in [2,3,4] do
    let g := graph d
    let mut mask := g.layer 0
    let mut all := 0
    for i in [:32] do
      all := all ||| mask
      unless states d i == support (d^d) mask && catalogue d i == support (d^d) all do
        throw <| IO.userError "dynamic program"
      IO.println s!"{d},{i},{(states d i).length},{(catalogue d i).length},{mask},{all}"
      mask := g.advance mask

end Experiments.MBReachStudy
