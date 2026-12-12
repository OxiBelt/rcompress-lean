import Checks.Common

namespace Checks
open RCompress LZ Deflate

def checkAdaptive (slots : Nat) (h xs : Bytes) : IO Unit := do
  let g := Shortest.graph h xs slots 32768
  let aux := RunEnds.secondary g slots (by decide : 3 ≤ limits.minLength)
  let base := Shortest.tokens (Shortest.fast h xs slots 32768)
  let split := Shortest.tokens (Shortest.changing h xs slots)
  let quick := Shortest.tokens (Shortest.runAware h xs slots)
  verify "partitioned score" (fixedBits base == fixedBits split && fixedBits split == fixedBits quick)
  verify "partitioned tokens" (decode limits h split == some xs && decode limits h quick == some xs)
  for i in [h.length:g.input.size] do
    let primary := g.meter i
    let divided := ((aux.first i).meter i).plus ((aux.second i).meter i)
    let direct := Graph.runWork aux i
    verify "same length set cardinality" (primary.priced == divided.priced &&
      primary.priced == direct.priced && primary.priced ≤ 256)
    verify "instrumentation fusion" (g.measured aux.cutoff i == primary &&
      (aux.second i).measured aux.cutoff i == (aux.second i).meter i)
    verify "chain elimination" (direct.visits ≤ divided.visits && direct.compared ≤ divided.compared)
    verify "correct cutoff" (aux.cutoff i == RunEnds.count g.input i)
    if g.input.size ≤ 20 then
      verify "row footprint" (primary.priced == ((g.spans i).flatMap Span.tokens).length)
  if h.isEmpty then
    let wire := Shortest.runs slots xs
    verify "guarded roundtrip" (inflate xs.length wire == some xs)
    verify "packed partition" (wire.length == (Shortest.adaptive slots xs).length)

def adaptive : IO Unit := do
  let mut total := 0
  for xs in Experiments.boundedWords 9 do
    let exact := fixedBits (best limits [] xs fixedBits)
    for slots in [1,17] do
      checkAdaptive slots [] xs
      verify "byte optimum" ((Shortest.runs slots xs).length == (exact+7)/8)
      total := total+1
  for slots in [0,1,64] do
    for h in [[],[9,7,7,7,7],List.replicate 19 0] do
      for xs in [Experiments.Depth.trap,[0,0,0,0,1],List.replicate 300 7,
          List.replicate 33 0 ++ [1] ++ List.replicate 44 0 ++ [1,2,3]] do
        checkAdaptive slots h xs
  IO.println s!"checked {total} run partitions, presets, length caps and single-bucket collisions"

end Checks
