import RCompress.Experiments.ResidualLimit

open RCompress Deflate Deflate.Describe Deflate.Describe.Number

namespace DZLongStudy

def rates (a r s c : Nat) : Prices := fun i =>
  if i == 0 then a else if i == 16 then r else if i == 17 then s else if i == 18 then c else 0

def test (seed : Bool) (c : Nat) (joint : Bool) : IO Unit := do
  let mut nCases := 0
  let mut done := 0
  let mut below := 0
  let mut ties := 0
  let mut highest := 0
  for a in [:8] do
    for r in [:8] do
      for s in [:8] do
        if (a == 1 && s == 1) == joint then continue
        let p := rates a r s c
        for n in [11:319] do
          nCases := nCases+1
          let stop := decide (skip p n)
          done := done+stop.toNat
          let cost := bill p 0 (pureLong n)
          if let some old := solveAt p 0 seed n (n/138) then
            let price := bill p 0 old
            if price < cost then
              unless !stop && (n%138 ≤ 30 || !joint) && n%138 ≤ 31 do
                throw <| IO.userError "early termination"
              below := below+1
              highest := max highest (n%138)
            if price == cost then ties := ties+1
  IO.println s!"{seed},{c},{joint},{nCases},{done},{below},{ties},{highest}"

end DZLongStudy

def main : IO Unit := do
  IO.println "seed,price18,separate,problems,pure_certified,cheaper_floor,ties,last_loss"
  for seed in [false,true] do
    for c in [1:8] do
      for joint in [false,true] do DZLongStudy.test seed c joint
