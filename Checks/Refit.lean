import Checks.Common

namespace Checks
open RCompress Deflate Deflate.Describe Deflate.Describe.Refit

def refit : IO Unit := do
  for s in [:19] do
    let rs := [Dynamic.Run.mk s 0]
    let a := fit rs
    verify "fill singleton" (4 ≤ a.length && a.length ≤ 19 && Joint.area a == 128 &&
      Joint.Raw a s == 1 && a.count 1 == 2)
  verify "fill empty" (fit [] == [1,1,0,0])
  let failure := (List.range 23).flatMap fun i =>
    List.replicate (1+(i*7+i*i*3)%19) (LZ.Token.lit (UInt8.ofNat (i*29)))
  for ts in [[],[LZ.Token.lit 65],failure,(List.range 256).map (LZ.Token.lit ∘ UInt8.ofNat)] do
    let b := Training.train ts
    let some ideal := Zeros.winner b | throw <| IO.userError "oracle"
    let some baseline := seed b | throw <| IO.userError "seed"
    let some one := search false 8 b | throw <| IO.userError "one"
    let some all := search true 8 b | throw <| IO.userError "all"
    let some best := explore 8 b | throw <| IO.userError "probe"
    verify "monotone refit" (ideal.length ≤ best.length && best.length ≤ all.length &&
      all.length ≤ one.length && one.length ≤ baseline.length)
    let entries := enlarged b
    verify "all masks" (entries.length == 9)
    for z in entries do
      let finish := iterate b z z.length
      verify "settled" ((Refit.step b finish).length == finish.length)
      verify "price and bits" (finish.bits.length == finish.length && finish.length ≤ z.length)
    if ts == failure then verify "local minimum" (all.length == 292 && best.length == 281)
  IO.println "field filling, bounded refits, six support probes and local minimum passed"

end Checks
