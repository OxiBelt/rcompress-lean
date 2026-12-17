import RCompress.Formats.Brotli.Segmentation.PairedGraphs

namespace Experiments.MCBuildStudy

open RCompress Brotli Brotli.Segment

open Brotli.Segment.Joint

def run : IO Unit := do
  IO.println "bytes,front,back,bitsCompared,activeEdges,digitPasses"
  let mut a := front 0
  let mut b := machine.layer 0
  for n in [:38] do
    let k := (support Joint.cap a).length
    unless a == b do throw <| IO.userError "orientation"
    IO.println s!"{n},{k},{(support Joint.cap b).length},{Joint.cap},{k*5},35"
    a := Joint.iterate a
    b := machine.advance b

end Experiments.MCBuildStudy
