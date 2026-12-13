import Checks.Common

namespace Checks
open RCompress Zstd Huffman Literals

private def compareTree (xs : Bytes) : IO Unit := do
  let b := Training.book xs
  let base := adaptive none xs
  let raw := Exchange.exhaustive xs base b
  let pick := Exchange.run none xs
  let ungated := Exchange.improve none xs
  let o := Exchange.summarize b xs
  let select := Exchange.Trial.finalists b xs.length base.size o
  let pairs := Exchange.Trial.all b
  verify "local search" (pairs.length ≤ 759 && select.length ≤ 30 &&
    select.length ≤ pairs.length && pick.size == raw.size && pick.size ≤ base.size &&
    pick.data == ungated.data && pick.data.length == pick.size)
  let some (out,_,[]) := Literals.read none xs.length pick.data
    | throw <| IO.userError "exchange section"
  verify "exchange section decoded" (out == xs)
  for t in pairs do
    let some score := t.candidate.score xs | throw <| IO.userError "unexpected loss of support"
    verify "exact delta" (score == t.estimate xs.length o && pick.size ≤ score)

def exchanges : IO Unit := do
  for n in [24,25,32,120,128,254,255] do
    let h := UInt8.ofNat n
    for xs in [[0,1,1] ++ List.replicate 32 2 ++ [h],
        [0,1,1,h] ++ List.replicate 16 2,
        [0,1,1,h-1,h-2] ++ List.replicate 32 h] do
      compareTree xs
  for n in [17,1023,1024,1025,3072] do
    compareTree ((List.range n).map fun i => ([1,2,4,17,128,253,254,255,1,1,2,1] : Bytes)[i%12]!)
  let a : Bytes := [0,1,1] ++ List.replicate 32 2 ++ [120]
  let b : Bytes := List.replicate 34 1 ++ [2,120]
  let before := adaptive none a
  let after := Exchange.run none a
  verify "local improvement" (before.size == 34 && after.size == 33 &&
    (adaptive before.next b).size == 13 && (Exchange.run after.next b).size == 17)
  for (scheme,expected) in [(trained,61),(Exchange.guarded,64)] do
    let frame := Group.frame (Group.withTrees scheme Group.identity) 36 (a++b)
    verify "reuse reversal" (frame.length == expected && Zstd.decode http 72 frame == some (a++b))
  IO.println "Exchange prices, bounded survivors, exhaustive agreement and a reuse reversal passed"

end Checks
