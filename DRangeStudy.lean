import RCompress.Formats.Deflate.DRangeModel

open RCompress Deflate Deflate.Describe Deflate.Describe.Pulse

namespace DRangeStudy

def test (n : Nat) : IO Unit := do
  let ws := Bank.prices false
  let table := Weighted.prepare ws n
  let total := Bank.space false n
  let key := fun x : Bank => Weighted.lookup table ws 0 x.coords - n/6
  let decode := fun i => Bank.lift (Weighted.restore table ws 0 n (Bank.shift n i))
  let mut count := 0
  let mut distinct : Std.HashSet Nat := {}
  if n ≤ 13 then
    let mut groups : List (List (List Batch)) := [[[]]]
    for j in [:n] do
      let mut next := []
      for (g,k) in groups.zipIdx do
        for tail in g do
          next := (Batch.mk 8 (j-k) :: tail) :: next
      groups := groups ++ [next]
    for (g,k) in groups.zipIdx do
      for bs in g do
        let x := collect bs
        let i := key x
        unless x.mass == k && collect x.realize == x && i < total && decode i == x do
          throw <| IO.userError "forward"
        distinct := distinct.insert i
        count := count+1
    unless total == distinct.size && count == 2^n do throw <| IO.userError "exhaustive"
  else
    for j in [:257] do
      let i := j*(total-1)/256
      let x := decode i
      unless x.mass ≤ n && collect x.realize == x && key x == i do
        throw <| IO.userError "inverse"
      distinct := distinct.insert i
      count := count+1
  IO.println s!"{n},{Weighted.count ws n},{n/6},{total},{count},{distinct.size}"

end DRangeStudy

def main : IO Unit := do
  IO.println "budget,raw,excluded,keys,checked,distinct"
  for n in (List.range 14 ++ [32,64,128,256,286,318]) do
    DRangeStudy.test n
