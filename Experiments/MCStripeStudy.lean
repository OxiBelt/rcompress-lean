import RCompress.Formats.Brotli.Segmentation.PeriodicBitplanes

namespace Experiments.MCStripeStudy

open RCompress Brotli Brotli.Segment

open Brotli.Segment.Joint

def run : IO Unit := do
  IO.println "stride,radix,periods,states,selected,other"
  for (s,d) in [(1,3),(3,3),(9,3),(27,4),(108,4),(432,4),(1728,4)] do
    let m := Joint.mask s d
    let yes := support Joint.cap m
    let explicit := (List.range Joint.cap).filter fun q => q/s%d == 0
    unless yes == explicit && m >>> Joint.cap == 0 && d*yes.length == Joint.cap do
      throw <| IO.userError "stripe"
    IO.println s!"{s},{d},{Joint.cap/(s*d)},{Joint.cap},{yes.length},{Joint.cap-yes.length}"

end Experiments.MCStripeStudy
