import RCompress.Formats.Brotli.Snapshots.Order.MiddleScoring

namespace Experiments.MTGoalStudy

open RCompress RCompress.Brotli RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.OrderDP

open RCompress.Brotli.Snapshots.OrderDP.Pages

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail.Prune

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail.Prune.Ranges

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail.Prune.Ranges.Scored

def run : IO Unit := do
  IO.println "kind,tail,leftPrior,rightPrior,thirdScore,requests,selected,first,second,third,minimum"
  let five := List.range 5 ++ List.replicate 11 0
  let blocked := [Witness.common,Witness.common,five,five] ++ List.replicate 12 Witness.allPage
  for (olderGroups,kind) in [Witness.specimen.earlier,blocked].zipIdx do
    for t in [1:17] do
      let f := Family.mk olderGroups (List.replicate t 8)
      let a := f.prepare Zeta.units 2 512 9
      let l := a.assign .sum
      let r := a.assign .body
      let c := a.assign .two
      let left := f.point l
      let right := f.point r
      let score := objective (f.target 9 .two) c
      let x := f.price 2 l
      let y := f.price 2 r
      let z := f.price 2 c
      let yes := Scored.test 9 olderGroups.length score right
      let calls := ((f.schedule 9 2).run a.assign).trace.length
      unless left.gap right && (calls != 3 || yes == decide (z < min x y)) do
        throw <| IO.userError "third test"
      if t == 4 then
        unless calls == 3 && x == 137 && y == 137 && yes == (kind == 0) do
          throw <| IO.userError "matched cases"
      IO.println s!"{kind},{t},{left.prior},{right.prior},{score},{calls},{yes && calls == 3},{x},{y},{z},{min (min x y) z}"

end Experiments.MTGoalStudy
