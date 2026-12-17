import RCompress.Formats.Brotli.Snapshots.Order.ShortAlphabet

namespace Experiments.MPFixedStudy

open RCompress RCompress.Brotli RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.OrderDP

open RCompress.Brotli.Snapshots.OrderDP.Pages

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail

def run : IO Unit := do
  IO.println "unit,labels,count,allowed,bytes,old,raw,reads"
  for k in [0,1,2,3,5,9,12,17] do
    for u in [0,1,2,4,8] do
      for extra in [0,1,7,65,129] do
        let vs := if k == 0 then [] else (List.range (k+extra)).map fun i =>
          UInt64.ofNat ((i%k)*(i%k)*1747+3)
        let base := vs.eraseDups
        let row := Tail.fixed defaultPolicy u base vs
        let old := Page.Ends.table u base vs
        unless row.isSome == (u == 0 || k ≤ 16) do throw <| IO.userError "guard"
        if let some a := row then
          unless a.bytes ≤ old.bytes do throw <| IO.userError "larger"
          for (v,i) in vs.zipIdx do
            unless a.lookup i == some v do throw <| IO.userError "wire"
          unless (a.lookup vs.length).isNone do throw <| IO.userError "past end"
          IO.println s!"{u},{k},{vs.length},true,{a.bytes},{old.bytes},{vs.length*8},{vs.length+1}"
        else IO.println s!"{u},{k},{vs.length},false,0,{old.bytes},{vs.length*8},0"

end Experiments.MPFixedStudy
