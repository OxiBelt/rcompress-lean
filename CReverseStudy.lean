import RCompress.Cost.BackwardField

open RCompress Wire Wire.Varint.Tiny
namespace CReverseStudy

def word (x width : Nat) : Bytes :=
  if width == 1 then [Varint.Tiny.low x]
  else Varint.Tiny.high x::(List.replicate (width-2) 128 ++ [0])

def oracle (x : Nat) (bs : Bytes) : List Nat :=
  (List.range 9).filterMap fun j =>
    if j+1 ≤ bs.length && Varint.field.all (bs.take (j+1)).reverse == some x then
      some (j+1)
    else none

def test (width : Nat) : IO Unit := do
  let mut tried := 0
  let mut passed := 0
  let mut diff := 0
  for x in [1:128] do
    let raw := word x width
    unless Varint.field.all raw == some x && raw.length == width do
      throw <| IO.userError "base"
    let bs := raw.reverse++[128,255,0,10,1,0]
    let mut samples := bs::(List.range width).map (bs.take ·)
    for i in [:width] do
      for j in [:8] do samples := bs.modify i (· ^^^ (1 <<< UInt8.ofNat j))::samples
    for sample in samples do
      let price := lengthAt x sample
      unless price.toList == oracle x sample && price == lengthAt x (sample.take 9) do
        throw <| IO.userError "alias"
      tried := tried+1
      if let some n := price then
        unless lengthAt x (sample.take 8++[Varint.Tiny.high x]) == some n do
          throw <| IO.userError "promise"
        passed := passed+1
        if n != width then diff := diff+1
  IO.println s!"{width},{tried},{passed},{diff}"

end CReverseStudy

def main : IO Unit := do
  IO.println "width,trials,accepted,different_length"
  for width in [1:10] do CReverseStudy.test width
