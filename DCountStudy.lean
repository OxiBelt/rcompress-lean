import RCompress.Formats.Deflate.PricePopulation

open RCompress Deflate Deflate.Describe Deflate.Describe.Pulse Nines PrefixCode
namespace DCountStudy

def trial (r cap : Nat) : IO Nat := do
  let total := Weighted.count weights cap
  let lost := excluded r
  let pairs := Weighted.enumerate [4,6] 308
  let mut brute := 0
  let mut ready := 0
  let rows := rare r
  for t in rows do
    for ys in pairs do
      let [q,v] := ys | throw <| IO.userError "pair"
      if ({t with q := q, v := v} : Row).toll ≤ 308 then brute := brute+1
  let table := Weighted.prepare weights cap
  for i in [:257] do
    let value := (total-1)*i/256
    let x := row r (Weighted.restore table weights 0 cap value)
    unless x.r == r && x.toll ≤ 308 do throw <| IO.userError "row"
    if x.s ≥ 11 then
      let some book := Dynamic.make .complete 286 (assign x.left ++ finish x.right)
        | throw <| IO.userError "book"
      let k := packed (batches (Joint.input book)) 9
      unless Bank.widen k == x.goal do throw <| IO.userError "signature"
      ready := ready+1
  unless rows.length == 3003 && pairs.length == 2054 && brute == lost do
    throw <| IO.userError "exception"
  IO.println s!"{r},{cap},{total},{rows.length*pairs.length},{lost},{total-lost},{ready}"
  return total-lost

end DCountStudy

def main : IO Unit := do
  IO.println "residue,budget,candidates,envelope,excluded,remaining,sampled_legal"
  let mut sum := 0
  for (r,cap) in [(0,308),(1,306),(2,305)] do sum := sum + (← DCountStudy.trial r cap)
  unless 541789769 ≤ sum && 2^29 < sum && sum ≤ 943071714 do
    throw <| IO.userError "capacity"
