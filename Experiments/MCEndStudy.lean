import RCompress.Formats.Brotli.Segmentation.PairedClosure

namespace Experiments.MCEndStudy

open RCompress Brotli Brotli.Segment

open Brotli.Segment.Joint

def run : IO Unit := do
  IO.println "length,reachable,bothSingular,shiftSingular,fermentSingular,bothRotations"
  let mut layer := Joint.front 0
  let mut seen := 0
  for n in [:39] do
    seen := seen ||| layer
    let cases := if n == 38 then seen else layer
    let codes := support Joint.cap cases
    let mut count := Array.replicate 4 0
    for c in codes do
      let key := (if Segment.collision 4 (c/27) then 0 else 2) +
        if Segment.collision 3 (c%27) then 0 else 1
      count := count.modify key (·+1)
      unless recover (observe c) == c do throw <| IO.userError "projection"
    let tag := if n == 38 then "union" else toString n
    IO.println s!"{tag},{codes.length},{count[0]!},{count[1]!},{count[2]!},{count[3]!}"
    layer := Joint.iterate layer

end Experiments.MCEndStudy
