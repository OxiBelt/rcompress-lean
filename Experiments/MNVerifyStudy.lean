import RCompress.Formats.Brotli.Snapshots.Order.GlobalOptimum

namespace Experiments.MNVerifyStudy

open RCompress RCompress.Brotli RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.OrderDP

open RCompress.Brotli.Snapshots.OrderDP.Pages

def run : IO Unit := do
  IO.println "labels,unit,words,accepted,bytes,reads,extra"
  for n in [1,3,7,12,15,16,17] do
    let base := (List.range n).map fun i => UInt64.ofNat (i*4097)
    for u in [0,1,2,4] do
      for len in [31,32,33,128] do
        let vs := (List.range len).map (fun i => getLabel base (i%n))
        let valid := u == 0 || (n ≤ 16 && len%(8*u) == 0)
        let row := alignedRow u base vs
        unless row.isSome == valid do throw <| IO.userError "scope"
        let old := (Page.Ends.table 0 base vs).bytes
        if let some x := row then
          for (v,i) in vs.zipIdx do
            unless x.lookup i == some v do throw <| IO.userError "value"
          unless (x.lookup len).isNone do throw <| IO.userError "end"
          IO.println s!"{n},{u},{len},true,{x.bytes},{len+1},{x.bytes-old}"
        else IO.println s!"{n},{u},{len},false,0,0,0"

end Experiments.MNVerifyStudy
