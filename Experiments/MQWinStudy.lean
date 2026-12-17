import RCompress.Formats.Brotli.Snapshots.Order.EmitWinner

namespace Experiments.MQWinStudy

open RCompress RCompress.Brotli RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.OrderDP

open RCompress.Brotli.Snapshots.OrderDP.Pages

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail.Prune

def run : IO Unit := do
  IO.println "labels,rows,units,period,fields,book,emitted,unpaged,tried,reads"
  for k in [1,2,3,4,7,9] do
    for n in [0,1,15,32,44,97,129] do
      let vs := (List.range n).map fun i => UInt64.ofNat ((i%k+i/17)%k*65539)
      let base := vs.eraseDups
      let us := [0,1,3,4,2,2,7,11,12,128]
      let a := propose independent defaultPolicy us base vs
      let chosen := Prune.make independent defaultPolicy us base vs
      let ref := Tail.choose defaultPolicy us base vs
      let unpaged := Page.Ends.table 0 base vs
      let book := Page.charge (base.map UInt64.toNat)
      unless a.best.bytes + book == chosen.bytes && chosen.bytes == ref.2.bytes &&
          chosen.bytes ≤ unpaged.bytes do throw <| IO.userError "price"
      for (v,i) in vs.zipIdx do
        unless chosen.lookup i == some v do throw <| IO.userError "emission"
      unless (chosen.lookup vs.length).isNone do throw <| IO.userError "past end"
      IO.println s!"{base.length},{n},{us.length},{a.best.unit},{a.best.bytes},{book},{chosen.bytes},{unpaged.bytes},{a.cost.solved},{n+1}"

end Experiments.MQWinStudy
