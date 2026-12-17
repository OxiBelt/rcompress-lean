import RCompress.Formats.Brotli.Segmentation.SeparatedAddition

namespace Experiments.MCCarryStudy

open RCompress Brotli Brotli.Segment

open Brotli.Segment.Joint

def run : IO Unit := do
  IO.println "width,pairs,fit,spills,badSum,crossed"
  for n in [1,2,3,4,8] do
    let mut fit := 0
    let mut spill := 0
    let mut bad := 0
    let mut cross := 0
    for x in [:256] do
      for y in [:256] do
        let valid := (List.range 9).all fun i => Joint.field n i x + Joint.field n i y < 2^n
        let independent := (List.range 9).all fun i =>
          Joint.field n i (x+y) == Joint.field n i x + Joint.field n i y
        if valid then fit := fit+1 else spill := spill+1
        if !independent then bad := bad+1
        if Joint.field n 1 (x+y) != Joint.field n 1 x + Joint.field n 1 y then cross := cross+1
        unless valid == independent do throw <| IO.userError "independence"
    IO.println s!"{n},65536,{fit},{spill},{bad},{cross}"

end Experiments.MCCarryStudy
