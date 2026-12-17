import RCompress.Formats.Brotli.Segmentation.StableLayer

namespace Experiments.MBRotateStudy

open RCompress Brotli Brotli.Segment

def run : IO Unit := do
  IO.println "states,length,phase,maskSize,union,rotation"
  for (d,start) in [(3,6),(4,12)] do
    let g := graph d
    let mut mask := g.layer start
    let all := algebra d
    let mut seen := g.through start
    for n in [start:1025] do
      let w := (n-start)%d
      let active := support (d^d) mask
      let catalogue := support (d^d) seen
      unless active == saturated d w && catalogue == all do throw <| IO.userError "period"
      if n ≤ 32 || n%128 == 0 then
        IO.println s!"{d},{n},{w},{active.length},{catalogue.length},{turn d w}"
      mask := g.advance mask
      seen := seen ||| mask

end Experiments.MBRotateStudy
