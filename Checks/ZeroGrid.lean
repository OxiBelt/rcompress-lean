import Checks.Common

namespace Checks
open RCompress Deflate Deflate.Describe Deflate.Describe.Joint

def zeroGrid : IO Unit := do
  let mut checks := 0
  for r in [:8] do
    for a in [:8] do
      for z in [:8] do
        let p := repeated r a 0 z
        let t := Zeros.build p 17
        for n in [0,1,2,3,6,10,11,17] do
          let curve := Zeros.curve p t n
          for c in [:8] do
            let reference := (piece (repeated r a c z) none 0 n).map Quote.price
            verify "all long prices" (Zeros.chargeAt curve c == reference)
            if n ≤ 2 then verify "literal-only" (Zeros.tiny n z == reference)
            checks := checks+1
  for (r,a,z) in [(0,0,0),(0,1,0),(1,0,1),(7,7,7),(1,5,7),(4,0,0)] do
    let p := repeated r a 0 z
    let table := Zeros.build p 318
    for n in [137,138,139,140,147,255,256,275,276,277,305,318] do
      let curve := Zeros.curve p table n
      for c in [0,1,3,7] do
        let reference := (piece (repeated r a c z) none 0 n).map Quote.price
        verify "boundary pricing" (curve.length ≤ 4 && Zeros.chargeAt curve c == reference)
        checks := checks+1
  for bs in [[],[⟨0,0⟩],[⟨0,1⟩,⟨1,3⟩,⟨0,1⟩],[⟨0,10⟩],[⟨0,5⟩,⟨0,26⟩]] do
    verify "ties and failures" (Zeros.pick bs == Joint.search bs)
  IO.println s!"checked {checks} factored zero prices and exact choice identity"

end Checks
