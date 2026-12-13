import Checks.Common

namespace Checks
open RCompress Wire Zstd

private def sourceBytes : Bytes := "ABCABCABCABC".toUTF8.toList

private def checkCuts (p : Policy) (wire : Bytes) (k : Nat) : IO Nat := do
  let result := Zstd.decode p k wire
  let mut tested := 0
  let machine := Incremental.machine p
  for i in [:wire.length+1] do
    for j in [i:wire.length+1] do
      let packets := [wire.take i,[],(wire.drop i).take (j-i),[],wire.drop j]
      verify "packet boundaries" (Incremental.file p k packets == result &&
        machine.chunks (Incremental.initial k) packets == result)
      tested := tested+1
  return tested

def zstdStream : IO Unit := do
  let raw := magic ++ [0x24,12,97,0,0] ++ sourceBytes
  let normal := raw ++ little 4 (XXH.checksum sourceBytes)
  let wrong := raw ++ little 4 (XXH.checksum sourceBytes + 1)
  let ignored := little 4 0x184d2a5c ++ little 4 3 ++ [11,22,33]
  let hello : Bytes := magic ++ [0x20,0x12,0x6d,0,0,0x38,104,101,108,108,111,32,10,1,0,49,74,17]
  let mut total := 0
  for wire in [[],ignored,ignored.dropLast,normal,wrong,normal.dropLast,hello,hello++normal,
      normal++ignored++hello,ignored++normal++[0],magic++[33,7,1,9,0,0,65]] do
    total := total + (← checkCuts http wire 30)
  total := total + (← checkCuts {http with maxWindow := 11} normal 12)
  total := total + (← checkCuts http (hello++hello) 35)
  for n in [:normal.length] do
    verify "premature EOF" ((Incremental.file http 12 [normal.take n]).isNone)
  for i in [:normal.length] do
    for v in [0,1,99,127,192,255] do
      let probe := normal.set i v
      verify "packet mutation" (Incremental.file http 128 (probe.map fun x => [x]) ==
        Zstd.decode http 128 probe)
  for n in [8:18] do
    let word := Expansion.witness n
    let size := Expansion.maximum n
    let some result := Incremental.file http size (word.map fun x => [x])
      | throw <| IO.userError "maximum expansion"
    verify "attained size" (word.length == n && result.length == size && result.all (· == 0))
    if size > 0 then
      verify "sharp limit" ((Incremental.file http (size-1) [word]).isNone)
  let some (waiting,first,tail) := Incremental.pull http (Incremental.initial 12) wrong
    | throw <| IO.userError "missing provisional bytes"
  verify "late integrity" (first == sourceBytes && tail.length == 4 &&
    !(Incremental.machine http).atEnd waiting && (Incremental.pull http waiting tail).isNone)
  let full := Expansion.witness 10
  let some (state,[],[]) := Incremental.pull http (Incremental.initial 131072) full.dropLast
    | throw <| IO.userError "early RLE"
  let some (last,out,[]) := Incremental.pull http state [0]
    | throw <| IO.userError "RLE finish"
  verify "one-byte release" (out.length == 131072 && (Incremental.owner last).left == 0 &&
    (Incremental.machine http).atEnd last)
  let rawHeader := plainHeader.bytes ++ little 3 (8*131072+1)
  let some (s,[],[]) := Incremental.pull http (Incremental.initial 131072)
      (rawHeader ++ List.replicate 131071 23)
    | throw <| IO.userError "raw wait"
  verify "attained pending storage" (Incremental.heldBytes s == 131071)
  IO.println s!"{total} Zstandard packet and pull partitions, integrity timing and tight resource bounds passed"

end Checks
