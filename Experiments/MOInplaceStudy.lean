import RCompress.Formats.Brotli.Snapshots.Order.InplaceStage

namespace Experiments.MOInplaceStudy

open RCompress RCompress.Brotli RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.OrderDP

open RCompress.Brotli.Snapshots.OrderDP.Pages

open RCompress.Brotli.Snapshots.OrderDP.Pages.Zeta

def run : IO Unit := do
  IO.println "length,bit,positionsChecked,setBits,changed,untouched"
  for n in [0,1,2,3,8,17,32,63,127,192] do
    let a := Array.ofFn fun i : Fin n => (i.val*i.val*19+71)%53
    for k in [:9] do
      let mut checked := 0
      for j in [:n+1] do
        let b := natural.advance k a j
        unless b.size == n do throw <| IO.userError "array length"
        for m in [:n] do
          let expected := if m < j && m.testBit k then natural.read a m + natural.read a (drop m k)
                         else natural.read a m
          unless natural.read b m == expected do throw <| IO.userError "overwritten source"
          checked := checked+1
      let finalA := natural.resident a k
      let touched := (List.range n).countP fun i => i.testBit k
      let changed := (List.range n).countP fun i => a[i]? != finalA[i]?
      IO.println s!"{n},{k},{checked},{touched},{changed},{n-touched}"

end Experiments.MOInplaceStudy
