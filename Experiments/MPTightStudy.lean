import RCompress.Formats.Brotli.Snapshots.Order.ThreeExamples

namespace Experiments.MPTightStudy

open RCompress RCompress.Brotli RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.OrderDP

open RCompress.Brotli.Snapshots.OrderDP.Pages

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail.Witness

def run : IO Unit := do
  IO.println "hint,cap,gridBytes,requests,cells,predecessors,header,payload,total,ordinalReads"
  for hint in [0,1,3,7,64] do
    for cap in [0,511,512,1024,131072] do
      let some result := orderFor ⟨Zeta.units,hint,cap⟩ 9 2 row | throw <| IO.userError "guard"
      let bank := specimen.prepare Zeta.units hint cap 9
      let wire := Page.Ends.build 2 (rank result.order row)
      unless result.trace == [Aim.sum,.body,.two] && wire.bytes == 136 &&
          bank.prior.extra ≤ cap do throw <| IO.userError "third"
      for (v,i) in row.zipIdx do
        unless (wire.lookup i).bind (fun r => result.order[r]?) == some v do
          throw <| IO.userError "lookup"
      IO.println s!"{hint},{cap},{bank.prior.extra},{result.trace.length},{Family.visits 9 result},{Family.choices 9 result},{wire.index.bytes.size},{wire.data.size},{wire.bytes},{row.length}"

end Experiments.MPTightStudy
