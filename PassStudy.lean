import RCompress.Algorithms.PassEngine
import RCompress.Cost.PassLower

open RCompress LZ Deflate Screen Residual

namespace PassStudy

def survey : Array (Array Nat) := Id.run do
  let mut levels := #[#[0]]
  for n in [:12] do
    let mut next := #[]
    for bill in levels[n]! do
      for delta in [7,8,10] do
        unless next.contains (bill+delta) do next := next.push (bill+delta)
    levels := levels.push next
  return levels

def countAt (n bill : Nat) :=
  (List.range 8).countP fun r =>
    n ≤ 8 || (n == 9 && bill < 90) || bill ≤ 80+r

def verify : IO Unit := do
  let mut ids : Std.HashMap (Nat × Nat) Nat := {}
  let mut signatures : Std.HashMap (Nat × List Nat) Nat := {}
  let mut left : Std.HashMap Nat Nat := {}
  let mut right : Std.HashMap Nat Nat := {}
  let mut states := 0
  let mut transitions := 0
  let mut outputs := 0
  signatures := signatures.insert (0,[0,0,0]) 0
  for depth in [:13] do
    let n := 12-depth
    for bill in survey[n]! do
      let count := countAt n bill
      let children := [7,8,10].map (fun d => ids.getD (n+1,bill+d) 0)
      let sig := (count,children)
      let i := signatures.getD sig signatures.size
      signatures := signatures.insert sig i
      ids := ids.insert (n,bill) i
      for q in [:8] do
        let s : Meter := ⟨n,bill,q⟩
        if good : Form s then
          states := states+1
          let here := Rows.cursor s good
          let r := here.row.val
          unless left.getD i r == r && right.getD r i == i && Rows.output here.row == count do
            throw <| IO.userError "partition"
          left := left.insert i r
          right := right.insert r i
          for j in [:10] do
            let token := letter ⟨j%10,by omega⟩
            let f := Rows.tick here token
            unless f == Rows.cursor (s.add token) (move good token) do
              throw <| IO.userError "jump"
            transitions := transitions + 1
          let ts := realize s
          for pos in [:8] do
            let reply := Rows.lookup ts pos
            unless reply == table ts pos && reply == quick pos ts do
              throw <| IO.userError "decision"
            outputs := outputs+1
  unless signatures.size == Rows.count && left.size == Rows.count && right.size == Rows.count do
    throw <| IO.userError "incomplete"
  IO.println s!"{ids.size} bill states, {signatures.size} rows, {states} summaries, {transitions} moves, {outputs} answers"

def dump : IO Unit := do
  IO.println "row,count,low,high,copy,packed"
  for n in [:Rows.count] do
    if small : n < Rows.count then
      let j : Rows.Row := ⟨n,small⟩
      IO.println s!"{n},{Rows.output j},{Rows.use j .low},{Rows.use j .high},{Rows.use j .matchCode},{Rows.bank[n]}"

end PassStudy

def main (args : List String) : IO Unit :=
  if args == ["--oracle"] then PassStudy.verify else PassStudy.dump
