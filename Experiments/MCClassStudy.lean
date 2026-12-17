import RCompress.Formats.Brotli.Segmentation.JointClassification

namespace Experiments.MCClassStudy

open RCompress Brotli Brotli.Segment

open Brotli.Segment.Joint

def run : IO Unit := do
  IO.println "length,checked,accepted,bothSingular,orientationOnly,exclusiveRejects"
  let mut layer := Joint.front 25
  for n in [25:49] do
    let mut accepted := 0
    let mut first := 0
    let mut second := 0
    let mut absent := 0
    for a in [:256] do
      for b in [:27] do
        let product := collision 4 a && collision 3 b
        let circle := descents a ≤ 1 && (collision 4 a || a == turn 4 (n%4)) && b == turn 3 (n%3)
        let possible := layer.testBit (Joint.join a b)
        unless possible == (product || circle) do throw <| IO.userError "classification"
        if possible then accepted := accepted+1
        if product then first := first+1
        if circle && !product then second := second+1
        if !possible && (collision 4 a || a == turn 4 (n%4)) &&
            (collision 3 b || b == turn 3 (n%3)) then absent := absent+1
    IO.println s!"{n},6912,{accepted},{first},{second},{absent}"
    layer := Joint.iterate layer

end Experiments.MCClassStudy
