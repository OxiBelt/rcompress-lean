import RCompress.Formats.Brotli.Snapshots.ReadOnlyRows
import RCompress.Formats.Brotli.Snapshots.Order.PeriodTotals

namespace Experiments.MQLimitsStudy

open RCompress RCompress.Brotli RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.OrderDP

open RCompress.Brotli.Snapshots.OrderDP.Pages

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail.Prune

def run : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "standard"
  IO.println "wordLen,length,labels,offers,filtered,attempts,calls,cells,choices,rawCellsOneCall,period,bytes,maskReads"
  for n in [4:25] do
    let vs := Palette.labels .flat (Palette.batch s.dict.words 2048 n)
    let base := vs.eraseDups
    let k := base.length
    let us := Tail.periods vs.length
    let x := propose independent defaultPolicy us base vs
    let m := x.cost
    let wire := emit base vs x.best
    unless m.solved+m.rejected == us.length && m.calls ≤ 3*(us.length-m.rejected) &&
        m.cells k ≤ 3*us.length*2^k && m.transitions k == m.calls*(k*2^k/2) do
      throw <| IO.userError "meter"
    for (v,i) in vs.zipIdx do
      unless wire.lookup i == some v do throw <| IO.userError "cache"
    IO.println s!"{n},{vs.length},{k},{us.length},{m.rejected},{m.solved},{m.calls},{m.cells k},{m.transitions k},{us.length*2^k},{x.best.unit*8},{wire.bytes},{vs.length*us.length}"

end Experiments.MQLimitsStudy
