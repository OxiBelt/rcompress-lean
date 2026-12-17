import RCompress.Formats.Brotli.Segmentation.TreePrefixes

namespace Experiments.MDTreeStudy

open RCompress Brotli Brotli.Segment

open Brotli.Segment.Lane

def run : IO Unit := do
  IO.println "states,size,pairs,levels,initial,comparisons"
  for d in [1,2,3,4] do
    for n in [:129] do
      let mut tests := 0
      for i in [:16] do
        let marks := (List.range n).map fun j => (j*97+i*23+j*j*37)%(d^d)
        for q in [:d] do
          let output := Lane.parallel d q marks
          unless output == carry d q marks && output.length == n &&
              ((shrink d marks).length == (n+1)/2) do throw <| IO.userError "schedule"
          tests := tests+1
      IO.println s!"{d},{n},{(n-1)/2},{height n},{d},{tests}"

end Experiments.MDTreeStudy
