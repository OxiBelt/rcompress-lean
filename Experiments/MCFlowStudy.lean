import RCompress.Formats.Brotli.Segmentation.VerifiedReachPass

namespace Experiments.MCFlowStudy

open RCompress Brotli Brotli.Segment

open Brotli.Segment.Joint

def run : IO Unit := do
  IO.println "length,states,seen,new,unattainable,independent,excluded"
  let mut current := front 0
  let mut known := 0
  for k in [:39] do
    let previous := known
    known := known ||| current
    let size := (support Joint.cap current).length
    let total := (support Joint.cap known).length
    let extra := (support Joint.cap (known ^^^ previous)).length
    let possible := (states 4 k).length * (states 3 k).length
    unless size ≤ possible && current >>> Joint.cap == 0 do throw <| IO.userError "pair"
    IO.println s!"{k},{size},{total},{extra},{Joint.cap-total},{possible},{possible-size}"
    current := Joint.iterate current

end Experiments.MCFlowStudy
