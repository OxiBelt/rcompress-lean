import RCompress.Formats.Brotli.Segmentation.FermentLane

namespace Experiments.MEFermentStudy

open RCompress Brotli Brotli.Segment

open Brotli.Segment.Lane

open Brotli.Segment.Lane.Pieces

def run : IO Unit := do
  IO.println "first,length,samples,changed,terminal,nonterminal,short"
  for head in ([65,97,122,123,191,192,223,224,240,255] : List UInt8) do
    let w := Rewrite.ferment.unit head
    for n in [1:w+1] do
      let mut changed := 0
      let mut last := 0
      for value in [:256] do
        let xs := head :: List.replicate (n-1) (UInt8.ofNat value)
        let ref := applyUnits .ferment true xs
        let actual := xs.zipIdx.map fun (b,i) => edit true w i b
        unless actual == ref do throw <| IO.userError "patch"
        for i in [:n] do
          if actual[i]? != xs[i]? then
            changed := changed+1
            if i+1 == w then last := last+1
      IO.println s!"{head.toNat},{n},256,{changed},{last},{changed-last},{decide (n < w)}"

end Experiments.MEFermentStudy
