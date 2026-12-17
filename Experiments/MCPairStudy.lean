import RCompress.Formats.Brotli.Segmentation.BothWidths

namespace Experiments.MCPairStudy

open RCompress Brotli Brotli.Segment

open Brotli.Segment.Joint

def run : IO Unit := do
  IO.println "shift,ferment,leaders,first,last,canonical"
  for pair in Joint.alphabet do
    let items := (List.range 256).filter fun i => Joint.tag (UInt8.ofNat i) == pair
    let x := Joint.sample pair
    for i in items do
      let a := [UInt8.ofNat i,255,0,97,128]
      let b := a.map (Joint.sample ∘ Joint.tag)
      unless paired a == paired b && paired a / 27 == Segment.summary (.shift 32768) a &&
        paired a % 27 == Segment.summary .ferment a do throw <| IO.userError "tag"
    IO.println s!"{pair.1},{pair.2},{items.length},{items.headD 256},{items.getLast?.getD 256},{x.toNat}"

end Experiments.MCPairStudy
