import RCompress.Formats.Brotli.Segmentation.DigitPopulation

namespace Experiments.MCMaskStudy

open RCompress Brotli Brotli.Segment

open Brotli.Segment.Joint

def run : IO Unit := do
  IO.println "bytes,reachable,cumulative,minimumBits,shortCodes"
  let mut mask := front 0
  let mut total := 0
  for k in [:38] do
    total := total ||| mask
    let count := Joint.pop 13 mask
    let ever := Joint.pop 13 total
    let needed := ((List.range 14).find? fun q => count ≤ 2^q).getD 14
    unless byLength[k]? == some count && byRadius[k]?.getD 5256 == ever &&
        needed ≤ 13 do throw <| IO.userError "census"
    IO.println s!"{k},{count},{ever},{needed},{2^needed-count}"
    mask := Joint.iterate mask

end Experiments.MCMaskStudy
