import RCompress.Experiments.LongPair

open RCompress Deflate Deflate.Describe Deflate.Describe.Number

namespace DZCurveStudy

def probe (n : Nat) : IO Unit := do
  let mut more := 0
  let mut collisions := 0
  let mut unique : Std.HashSet (Option Nat × Option Nat) := {}
  let mut cold : Std.HashSet (Option Nat) := {}
  for r in [:8] do
    for s in [:8] do
      for d in [:8] do
        let v := Cache.endpoint r s d n
        let w := Cache.record r s d n
        unless v == w do throw <| IO.userError "second"
        more := more+(Cache.second r s d n).toNat
        unique := unique.insert (v.cold,v.read 7)
        cold := cold.insert v.cold
  if n ≤ 256 then
    let ll := if n == 256 then List.replicate 256 0 ++ [1]
      else List.replicate n 0 ++ [1] ++ List.replicate (255-n) 0 ++ [1]
    let some b := Dynamic.make .complete 257 (ll++[0]) | throw <| IO.userError "positions"
    let bs := batches (Joint.input b)
    let visited := Cache.extra 1 0 0 bs
    unless visited ≤ 1 && Cache.extra 1 1 1 bs ≤ 1 do throw <| IO.userError "compression"
    collisions := visited
  IO.println s!"{n},{more},{unique.size-cold.size},{collisions}"

end DZCurveStudy

def main (args : List String) : IO Unit := do
  IO.println "widths,second_requests,classes_lost,example_extra"
  for n in [:319] do
    if !args.contains "--quick" || [0,1,2,3,10,11,138,139,141,168,169,170,256,278,318].contains n then
      DZCurveStudy.probe n
