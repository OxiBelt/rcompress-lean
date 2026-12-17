import RCompress.Formats.Brotli.Snapshots.Order.ThreeRequired

namespace Experiments.MPSharpStudy

open RCompress RCompress.Brotli RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.OrderDP

open RCompress.Brotli.Snapshots.OrderDP.Pages

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail.Witness

def run : IO Unit := do
  IO.println "rotation,reverse,firstPrior,lastPrior,middlePrior,first,second,middle,requests,chosen"
  let rest := List.range 6 |>.map (·+2)
  for k in [:6] do
    for swap in [false,true] do
      let group := (if swap then [1,0] else [0,1]) ++ (rest.drop k ++ rest.take k)
      let l := 8::group
      let r := group ++ [8]
      let c := group.take 2 ++ [8] ++ group.drop 2
      let g : Search := fun a => match a with
        | .sum => l | .body => r | .two => c
      let x := (specimen.schedule 9 2).run g
      let left := emitted 2 row l
      let right := emitted 2 row r
      let center := emitted 2 row c
      let price := emitted 2 row x.order
      unless left == 137 && right == 137 && center == 136 && price == 136 &&
          x.trace.length == 3 && x.order == c do throw <| IO.userError "tie bypass"
      IO.println s!"{k},{swap},{(specimen.point l).prior},{(specimen.point r).prior},{(specimen.point c).prior},{left},{right},{center},{x.trace.length},{price}"

end Experiments.MPSharpStudy
