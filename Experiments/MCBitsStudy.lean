import RCompress.Formats.Brotli.Segmentation.PairedLowerBound

namespace Experiments.MCBitsStudy

open RCompress Brotli Brotli.Segment

open Brotli.Segment.Joint

def run : IO Unit := do
  IO.println "length,states,forcedCollisions,truncatedPairs,shiftWitness,fermentWitness"
  let mut s := Joint.front 0
  for n in [:32] do
    let count := Joint.pop 13 s
    let mut pairs := 0
    let mut shift := 0
    let mut ferment := 0
    for i in [:Joint.cap-4096] do
      if s.testBit i && s.testBit (i+4096) then
        pairs := pairs+1
        let distinguish := fun op => (List.range (Segment.width op)).any fun q =>
          let actual := Segment.ending op 0 [leader q]
          observe i op actual != observe (i+4096) op actual
        let a := distinguish (.shift 0)
        let b := distinguish .ferment
        if a then shift := shift+1
        if b then ferment := ferment+1
        unless a || b do throw <| IO.userError "separation"
    unless pairs ≥ count-4096 && (n < 16 || count > 4096) do throw <| IO.userError "bits"
    IO.println s!"{n},{count},{count-4096},{pairs},{shift},{ferment}"
    s := Joint.iterate s

end Experiments.MCBitsStudy
