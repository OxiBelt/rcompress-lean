import RCompress.Formats.Brotli.Snapshots.Order.SweepMeter

namespace Experiments.MQLiveStudy

open RCompress RCompress.Brotli RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.OrderDP

open RCompress.Brotli.Snapshots.OrderDP.Pages

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail.Prune

def run : IO Unit := do
  IO.println "positions,menu,offers,inside,outside,screened,solved,calls"
  for n in [0,1,7,8,9,15,16,17,65,129,257,511,1024] do
    let xs := (List.range n).map fun i => (i/13+i%3)%5
    let units := Tail.periods n
    for (us,k) in [units,units.reverse,Tail.powers,0::(units++[n+1]++units)].zipIdx do
      let x := Prune.sweep independent defaultPolicy 5 xs us
      let m := x.cost
      let inside := us.countP fun j => j > 0 && j*8 < n
      unless m.visits == us.length && m.trials == inside && m.outside+inside == us.length &&
          units.length == (n-1)/8 do throw <| IO.userError "meter"
      IO.println s!"{n},{k},{us.length},{inside},{m.outside},{m.rejected},{m.solved},{m.calls}"

end Experiments.MQLiveStudy
