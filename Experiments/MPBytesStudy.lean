import RCompress.Formats.Brotli.Snapshots.Order.OptimalRow

namespace Experiments.MPBytesStudy

open RCompress RCompress.Brotli RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.OrderDP

open RCompress.Brotli.Snapshots.OrderDP.Pages

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail

def run : IO Unit := do
  IO.println "labels,unit,length,granted,calls,model,emitted,baseline,reads"
  for n in [1,2,4,8,9,12,16,17] do
    for u in [0,1,2,4] do
      for len in [0,1,15,16,17,129,260] do
        let xs := (List.range len).map fun i => (i/(2+u)+i%3)%n
        let result := orderFor defaultPolicy n u xs
        unless result.isSome == (n ≤ 16 && u > 0) do throw <| IO.userError "grant"
        let base := (Page.Ends.encode u xs).bytes
        if let some k := result then
          let ids := rank k.order xs
          let actual := Page.Ends.build u ids
          let cost := (family u xs).price u k.order
          unless cost == actual.bytes && cost ≤ base do throw <| IO.userError "minimum"
          for (i,j) in xs.zipIdx do
            unless (actual.lookup j).bind (fun r => k.order[r]?) == some i do
              throw <| IO.userError "ordinal read"
          IO.println s!"{n},{u},{len},true,{k.trace.length},{cost},{actual.bytes},{base},{len}"
        else IO.println s!"{n},{u},{len},false,0,0,0,{base},0"

end Experiments.MPBytesStudy
