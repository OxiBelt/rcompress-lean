import RCompress.Formats.Brotli.Segmentation.OneDigitTransfer

namespace Experiments.MCLaneStudy

open RCompress Brotli Brotli.Segment

open Brotli.Segment.Joint

def run : IO Unit := do
  IO.println "stride,radix,symbol,pattern,active,images,merged"
  let positions := List.range Joint.cap
  let samples := [[],positions,positions.filter (fun i => i%2 == 0),
    positions.filter (fun i => i%13 < 4),[0,1,2,3,6909,6910,6911]]
  for (xs,k) in samples.zipIdx do
    let source := Graph.gather xs (fun i => 2^i)
    for (s,d) in [(1,3),(3,3),(9,3),(27,4),(108,4),(432,4),(1728,4)] do
      for x in [:d] do
        let next := moveBit s d x source
        let explicit := Graph.gather xs fun i => 2^(Joint.update s d x i)
        let count := (support Joint.cap next).length
        unless next == explicit && next >>> Joint.cap == 0 && count ≤ xs.length do
          throw <| IO.userError "image"
        IO.println s!"{s},{d},{x},{k},{xs.length},{count},{xs.length-count}"

end Experiments.MCLaneStudy
