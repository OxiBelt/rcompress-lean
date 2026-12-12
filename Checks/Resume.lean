import Checks.Common

namespace Checks
open RCompress Brotli Resume Experiments.Interrupt

def resume : IO Unit := do
  let some s := standard | throw <| IO.userError "Brotli data"
  let raw := (List.range 20).map UInt8.ofNat
  let stored := directStore raw
  let almost := snapshots s five 5
  verify "partial literal insertion" (five.length == 11 && almost[9]? == some (0,0) &&
    almost[10]? == some (0,2) && almost[11]? == some (5,5))
  let history := snapshots s stored 20
  for n in [:21] do
    verify "stored readiness" (history[3+n]?.map Prod.snd == some n)
  let examples : List (Bytes × Bytes) := [
    (stored,raw),(five,[65,66,65,66,65]),(directStore [],[]),
    (Uniform.Tile.shortest 34 2519,List.replicate 2519 34),
    ([31,17,0,0,164,20,64,114,16,69,144,169,195,115,250,5],"hello hello hello\n".toUTF8.toList)]
  let mut partitions := 0
  for (word,out) in examples do
    let init := Resume.start s.context (ordinary s) false
    let n := out.length
    for i in [:word.length+1] do
      let left := word.take i
      let tail := word.drop i
      let c := fastFeed init n left
      let m := c.stage.produced
      verify "committed prefix" (m ≤ n && c.stage.buffer.toList == out.take m)
      for j in [:tail.length+1] do
        let q := fastFeed c n (tail.take j)
        let through := fastFeed q n (tail.drop j)
        verify "checkpoint playback" (through.finish == some out)
        partitions := partitions+1
      verify "empty flush" ((c.feed n []).finish == c.finish)
    for w in [0,1,2,3,4,8,16,32] do
      verify "chunk widths" (incremental s.context (ordinary s) false w n word == some out)
      if n > 0 then verify "cap failure" ((incremental s.context (ordinary s) false w (n-1) word).isNone)
  for i in [:five.length] do
    for bit in [:8] do
      let bad := five.modify i (fun b => b ^^^ (1 <<< UInt8.ofNat bit))
      verify "corrupt stream comparison" (incremental s.context (ordinary s) false 1 20 bad ==
        Brotli.decompress s 20 bad)
  IO.println s!"Brotli resume, {partitions} three-way partitions and early literal availability passed"

end Checks
