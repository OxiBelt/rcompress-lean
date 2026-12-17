import RCompress.Formats.Brotli.Snapshots.Order.RollingScreen

namespace Experiments.MRFoldStudy

open RCompress RCompress.Brotli RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.OrderDP

open RCompress.Brotli.Snapshots.OrderDP.Pages

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail.Prune

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail.Prune.Ranges

def run : IO Unit := do
  IO.println "labels,n,periods,doubles,maskBytes,unit,bytes,calls,reads"
  for k in [1,2,4,5,7,9] do
    for n in [0,1,7,9,24,25,65,129,257,1024] do
      let vs := (List.range n).map fun i => UInt64.ofNat ((i/19+5*i)%k*171)
      let base := vs.eraseDups
      let a := Ranges.select defaultPolicy base vs
      let b := propose independent defaultPolicy (Tail.periods n) base vs
      let fields := Ranges.output defaultPolicy base vs
      let masks := 2*a.table.masks.size
      unless a.state == b && masks == 2*((n+7)/8) && a.doubles == ((n-1)/8).log2 do
        throw <| IO.userError "range schedule"
      for (v,i) in vs.zipIdx do
        unless fields.lookup i == some v do throw <| IO.userError "stamp"
      unless (fields.lookup n).isNone do throw <| IO.userError "bound"
      IO.println s!"{base.length},{n},{(n-1)/8},{a.doubles},{masks},{b.best.unit},{fields.bytes},{b.cost.calls},{n+1}"

end Experiments.MRFoldStudy
