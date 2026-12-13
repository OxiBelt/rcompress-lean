import Checks.Common

namespace Checks
open RCompress Brotli Write Train

def trainingBrotli : IO Unit := do
  let some codec := standard | throw <| IO.userError "Brotli dictionary"
  for xs in [[],[0],[1,2],[0,1,2,3,4,0,1,2,3],[1,2,3,4,5,5],List.replicate 18 172] do
    let chosen := adaptive xs
    verify "adaptive size" (chosen.length ≤ storedSize xs.length)
    verify "adaptive round trip" (decompress codec xs.length chosen == some xs)
    if !xs.isEmpty then
      let pureBits := plan .payload xs
      let swept := plan .sweep xs
      verify "depth choices" (swept.total ≤ pureBits.total &&
        chosen.length ≤ prediction xs.length swept)
  let events := [1,2,3,4,5,5]
  let some a := fitBooks 6 events | throw <| IO.userError "depth bank"
  let some b := Oracle.exact 6 events | throw <| IO.userError "small oracle"
  verify "six position counterexample" (a.total == 39 && b.total == 33 &&
    b.data == 15 && b.book.bits.length == 18)
  let e := Extension.result 21 Hole.data
  verify "byte alphabet witness" (e.total == 33 && e.data == 15 && !(e.book.word 0).isEmpty)
  verify "insertion and stored sizes" ((packed e.book Hole.data).length == 12 &&
    (Extension.encode 21 Hole.data).length == 10)
  verify "threshold cap" ((PrefixCode.PM.Gaps.thresholds PrefixCode.PM.Gaps.peaks).length == 21)
  for data in [Hole.data,[0,0,3,7,18,45,60,255,255],List.replicate 100 45,[]] do
    for budget in [0,1,21] do
      let expected := Extension.encode budget data
      for mode in [Run.Dual.Mode.once,.peak,.target] do
        verify "dual wire identity" (Prune.encode mode budget data == expected)
  IO.println "Brotli learned books, adaptive blocks and the six-position counterexample passed"

end Checks
