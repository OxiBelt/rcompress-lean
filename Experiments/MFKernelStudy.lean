import RCompress.Formats.Brotli.Segmentation.BoundedCertificate

namespace Experiments.MFKernelStudy

open RCompress Brotli Brotli.Segment

open Brotli.Segment.Tile Brotli.Segment.Lane

def run : IO Unit := do
  IO.println "height,size,mergeLimit,first,last"
  for h in [:11] do
    let n := 2^h
    for size in [0,n/2,n-1,n] do
      let input := (List.range size).map fun i => (i*257+13)%557
      let ordered := sortKeys h input
      unless ordered == input.mergeSort && adjacent ordered == Tile.distinct input do
        throw <| IO.userError "sort"
      IO.println s!"{h},{size},{h*size},{ordered.headD 0},{ordered.getLast?.getD 0}"

end Experiments.MFKernelStudy
