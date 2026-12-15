import RCompress.Formats.Deflate.DTilesModel

open RCompress Deflate Deflate.Describe Deflate.Describe.Pulse Nines
namespace DTilesStudy

def test (i : Nat) : IO Unit := do
  let mut ids : Std.HashSet Nat := {}
  let mut maxLL := 0
  let mut maxDD := 0
  let mut atLimit := 0
  let mut continuing := 0
  let mut crosses := 0
  for x in seeds i do
    let ys := x.pattern.map (fun b => if b then 9 else 0)
    let ll := x.left.count true
    let dd := x.right.count true
    let key := x.goal.narrow
    unless x.r ≤ 2 && 11 ≤ x.s && x.toll ≤ 308 && ys.length == 316 &&
        stats (batches ys) 9 == x.goal && !ids.contains key &&
        ll ≤ 276 && dd ≤ 22 && ll+dd == x.goal.mass do throw <| IO.userError "layout"
    maxLL := max maxLL ll
    maxDD := max maxDD dd
    if x.toll == 308 then atLimit := atLimit+1
    if dd > 0 then continuing := continuing+1
    if ys[285]? == some 9 && ys[286]? == some 9 then crosses := crosses+1
    ids := ids.insert key
  IO.println s!"{i+1},{ids.size},{maxLL},{maxDD},{atLimit},{continuing},{crosses}"

end DTilesStudy

def main : IO Unit := do
  IO.println "residue,rows,max_ll,max_dd,budget_hit,dd_occupied,run_crosses"
  for i in [:5] do DTilesStudy.test i
