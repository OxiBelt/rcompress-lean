import Checks.Common

namespace Checks
open RCompress Zstd Schedule Retention

private def compareRows (src : Group.Source) (xs : Bytes) (width : Nat) : IO Unit := do
  let rows := prepare pair src width xs
  let q := solve rows none
  let path := q.trace rows none
  let localPath := Retention.quick rows none
  let exact := render path
  verify "schedule structure" (path.length == rows.length && q.marks.length + q.wait ≤ rows.length &&
    exact.length == 6+q.cost && q.cost == bill path && q.cost ≤ bill localPath &&
    exact.length ≤ (Group.frame (Group.engine src false) width xs).length)
  verify "schedule effort" ((measure rows).1 + (measure rows).2 == work rows &&
    work rows ≤ rows.length^2)
  let global := frame (augmented xs) src width xs
  let one := frame trained src width xs
  verify "nested menus" (global.length ≤ exact.length && exact.length ≤ one.length)
  for word in [exact,global,one,render localPath] do
    verify "schedule frame" (Zstd.decode http xs.length word == some xs &&
      Zstd.decode (Group.profile .inclusive) xs.length word == some xs &&
      (Zstd.decode http xs.length word.dropLast).isNone)
    if !xs.isEmpty then
      verify "schedule limit" ((Zstd.decode http (xs.length-1) word).isNone)

def schedules : IO Unit := do
  let tiny : Bytes := [0,1,0,1,0,1]
  let x := tiny ++ tiny ++ tiny
  let short := prepare pair Group.identity 6 x
  let path := Schedule.choose short
  verify "pay first" (path.map (fun a => a.item.fee) == [10,8,8] &&
    (enumerate short none).length == 8 &&
    (render path).length == 32 && (render (Retention.quick short none)).length == 33)
  let y : Bytes := [0,1,1] ++ List.replicate 32 2 ++ [120] ++ List.replicate 34 1 ++ [2,120]
  let reversal := prepare pair Group.identity 36 y
  verify "reuse reversal resolved" ((enumerate reversal none).length == 6 &&
    (render (Schedule.choose reversal)).length == 61 &&
    (render (Retention.quick reversal none)).length == 64 &&
    (frame (augmented y) Group.identity 36 y).length == 60)
  for src in [Group.identity,Group.greedy 32 8,Estimate.source 258 32 8] do
    for (word,w) in [([],0),([255],1),(x,6),(y,36),(x++y,20),
        (List.replicate 520 42,256),
        ((List.range 2048).map fun i => UInt8.ofNat (i%7),1024)] do
      compareRows src word w
  IO.println "Scheduled frame bounds, both endpoints, menu containment and nonlocal winners passed"

end Checks
