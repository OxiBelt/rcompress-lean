import RCompress.Formats.Brotli.Segmentation.PrependCode

namespace Experiments.MBFirstStudy

open RCompress Brotli Brotli.Segment

def run : IO Unit := do
  IO.println "states,request,tables,comparisons,images"
  for d in [1,2,3,4,5] do
    for x in [:d] do
      let mut values := Array.replicate (d^d) false
      for q in [:d^d] do
        let fast := Segment.prepend d x q
        let via := Segment.merge d (table d [x]) q
        unless fast == via && fast < d^d do throw <| IO.userError "prepend"
        values := values.set! fast true
      IO.println s!"{d},{x},{d^d},{d^d},{values.toList.count true}"

end Experiments.MBFirstStudy
