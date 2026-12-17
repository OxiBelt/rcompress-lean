import RCompress.Formats.Brotli.Snapshots.Order.CardinalFloor

namespace Experiments.MPMinorStudy

open RCompress RCompress.Brotli RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.OrderDP

open RCompress.Brotli.Snapshots.OrderDP.Pages

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail.Witness

def run : IO Unit := do
  IO.println "lastWidth,orders,priorMinimum,priorMaximum,attainedAtMinimum,price,bodyFloor"
  let mut amount := Array.replicate 5 0
  let mut low := Array.replicate 5 100
  let mut high := Array.replicate 5 0
  let mut ties := Array.replicate 5 0
  for o in alternatives 9 do
    let w := width o [8]
    let p := width o [0,1] + width o (List.range 8) + 56
    let bound := if w ≤ 1 then 62 else if w ≤ 3 then 61 else 60
    unless p ≥ bound && w ≤ 4 do throw <| IO.userError "floor"
    let old := low[w]?.getD 100
    if p < old then ties := ties.setIfInBounds w 0
    if p ≤ old then ties := ties.modify w Nat.succ
    amount := amount.modify w Nat.succ
    low := low.modify w (min p)
    high := high.modify w (max p)
  unless amount.foldl (·+·) 0 == 362880 do throw <| IO.userError "permutation count"
  for w in [:5] do
    let floor := if w ≤ 1 then 62 else if w ≤ 3 then 61 else 60
    let p := low[w]?.getD 100
    unless p == floor do throw <| IO.userError "attainment"
    let a := Point.mk p w
    IO.println s!"{w},{amount[w]?.getD 0},{p},{high[w]?.getD 0},{ties[w]?.getD 0},{a.bytes 2 4 17},{floor}"

end Experiments.MPMinorStudy
