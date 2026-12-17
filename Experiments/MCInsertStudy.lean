import RCompress.Formats.Brotli.Segmentation.MixedRadixStep

namespace Experiments.MCInsertStudy

open RCompress Brotli Brotli.Segment

open Brotli.Segment.Joint

def run : IO Unit := do
  IO.println "stride,radix,coordinates,symbol,states,unchanged"
  for (s,d,k) in [(1,3,3),(27,4,4),(1,4,4),(256,3,3)] do
    for x in [:d] do
      let mut same := 0
      for i in [:Joint.cap] do
        let lo := i%s
        let high := i/(s*d^k)
        let f := digit d (i/s)
        let original := embed s d lo high f k
        let expected := embed s d lo high (fun q => Segment.step (f q) x) k
        let actual := Joint.block s d x original k
        unless original == i && actual == expected && actual < Joint.cap do
          throw <| IO.userError "block"
        if actual == i then same := same+1
      IO.println s!"{s},{d},{k},{x},{Joint.cap},{same}"

end Experiments.MCInsertStudy
