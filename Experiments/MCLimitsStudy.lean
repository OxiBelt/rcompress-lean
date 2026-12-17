import RCompress.Formats.Brotli.Segmentation.ExactGranularity

namespace Experiments.MCLimitsStudy

open RCompress Brotli Brotli.Segment

open Brotli.Segment.Joint

def run : IO Unit := do
  IO.println "bytes,reachable,bits,slack,independent,saved,checks"
  let mut seen := Joint.front 0
  for n in [:32] do
    let xs := support Joint.cap seen
    let b := minimumBits n
    let bits := fun k => ((List.range 14).find? fun t => (k : Nat) ≤ 2^t).getD 14
    let prior := bits (states 3 n).length + bits (states 4 n).length
    let indices := [0,1,xs.length/2,xs.length-1] ++
      (List.range 64).map fun i => (i*691)%xs.length
    for i in indices do
      let p := xs[i%xs.length]!
      unless Joint.fetch xs (Joint.index xs b p) == p do throw <| IO.userError "rank"
    unless b == bits xs.length && b ≤ prior do throw <| IO.userError "width"
    IO.println s!"{n},{xs.length},{b},{2^b-xs.length},{prior},{prior-b},{indices.length}"
    seen := Joint.iterate seen

end Experiments.MCLimitsStudy
