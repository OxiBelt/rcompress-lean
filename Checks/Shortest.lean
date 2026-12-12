import Checks.Common

namespace Checks
open RCompress LZ Deflate

def shortest : IO Unit := do
  let mut total := 0
  let mut bitWins := 0
  let mut byteWins := 0
  for xs in Experiments.boundedWords 10 do
    let full := best limits [] xs fixedBits
    let greedy := Graph.encode limits 17 32768 [] xs
    let solution := Shortest.tokens (Shortest.fast [] xs 17 32768)
    let needed := fixedBits solution
    verify "graph optimum" (fixedBits full == needed)
    verify "optimal round trip" (inflate xs.length (Packed.block 64 solution) == some xs)
    if needed < fixedBits greedy then bitWins := bitWins+1
    if Packed.bytesFor solution < Packed.bytesFor greedy then byteWins := byteWins+1
    let mut prev := 9*xs.length+10
    for depth in [0,1,2,4,32768] do
      let a := Shortest.reference [] xs 1 depth
      let b := Shortest.fast [] xs 1 depth
      let bits := fixedBits (Shortest.tokens b)
      verify "bounded exhaustive equality" (bits == fixedBits (Shortest.tokens a))
      verify "depth order" (bits ≤ prev)
      prev := bits
    verify "all-collision optimum" (prev == needed)
    total := total+1
  IO.println s!"checked {total} exhaustive DP problems, {bitWins} bit wins, {byteWins} byte wins"
  for history in [[],[1,2,3,1,2,3],List.replicate 9 0] do
    for xs in [Experiments.Depth.trap,List.replicate 20 0,[1,2,3,1,2,3,1,2,3,1,2]] do
      for depth in [0,1,4,64] do
        let out := Shortest.tokens (Shortest.fast history xs 8 depth)
        let price := fixedBits out
        verify "preset DP" (LZ.decode limits history out == some xs &&
          price ≤ fixedBits (Graph.encode limits 8 depth history xs))
        let g := Shortest.graph history xs 8 depth
        for i in [history.length:g.input.size] do
          verify "span pruning" (g.spans i == g.thin i &&
            ((g.spans i).flatMap Span.tokens).length ≤ 256)
  let trap := Experiments.Depth.trap
  verify "avoid deeper regression" ((Shortest.compress 64 8 trap).length ≤ 8)

end Checks
