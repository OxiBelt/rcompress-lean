import Checks.Training

namespace Checks
open RCompress Deflate Deflate.Dynamic Deflate.Describe Deflate.Describe.Joint PrefixCode

def capacityCheck (n salt : Nat) : IO Unit := do
  let R : Tariff := fun s d =>
    if d == 0 && (salt+s)%3 == 0 then none else some ((s*d+d*d+7*salt)%11)
  let ws := symbols.take n
  let table := solveTable R ws
  let mut reference : Array (Option Nat) := Array.replicate 129 none
  for size in [:n+1] do
    for fields in lists 8 size do
      let room := area fields
      if room > 128 then continue
      -- Pad explicitly, including the disabled-price checks.
      let padded := fields ++ List.replicate (n-size) 0
      let some scores := (ws.zip padded).mapM (fun (s,d) => R s d) | continue
      let value := 3*size + scores.sum
      reference := reference.modify room (fun a => some (min (a.getD value) value))
  for j in [:129] do
    verify "exact capacity" ((cell table j).map Joint.Choice.price == reference[j]?.join)

def reduced : Books where
  literals := 0 :: List.replicate 256 8
  distances := [0]
  left := by decide +kernel
  right := by decide +kernel

def joint : IO Unit := do
  for n in [:5] do
    for salt in [:7] do capacityCheck n salt
  let mut tried := 0
  let mut legal := 0
  let mut possible := 0
  let mut candidate := none
  for k in [4,5] do
    for ds in lists 8 k do
      tried := tried + 1
      let widths := scatter ds
      if used widths 7 != 128 then continue
      legal := legal+1
      let some z := prepare .complete reduced ds | continue
      possible := possible+1
      candidate := some (min z.length (candidate.getD z.length))
  let some result := Joint.emit reduced | throw <| IO.userError "missing joint price"
  verify "enumerated short header" (candidate == some result.length)
  verify "length field limit" (result.info.fields.length == 5)
  verify "complete reduced header" ((Dynamic.readHeader .complete result.bits).isSome)
  let dense := Training.train ((List.range 256).map fun i => LZ.Token.lit (UInt8.ofNat i))
  for b in [dense,Dynamic.dense] do
    let some x := Joint.emit b | throw <| IO.userError "no full solution"
    let some (books,extra) := Dynamic.readHeader .complete x.bits | throw <| IO.userError "read header"
    verify "metadata roundtrip" (x.bits.length == x.length && extra.isEmpty &&
      books.literals == b.literals && books.distances == b.distances &&
      x.length ≤ (standard.encode b).length)
  IO.println s!"checked 4515 capacity states and {tried} small assignments, {legal} complete, {possible} usable"

end Checks
