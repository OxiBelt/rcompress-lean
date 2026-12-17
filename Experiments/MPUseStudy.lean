import RCompress.Formats.Brotli.Snapshots.Order.UnalignedMenu

namespace Experiments.MPUseStudy

open RCompress RCompress.Brotli RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.OrderDP

open RCompress.Brotli.Snapshots.OrderDP.Pages

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail

def run : IO Unit := do
  IO.println "labels,length,options,orders,unit,bytes,unpaged,oracle,recovered"
  let us := [1,2,3,4,7]
  for n in [1:6] do
    let base := (List.range n).map fun i => UInt64.ofNat (i*8707+13)
    let all := (alternatives n).map (arrange base)
    for length in [11,25,33,71,97] do
      let vs := (List.range length).map fun i =>
        getLabel base (if i < n then i else (i/8+(if i%19 == 0 then 2 else 0))%n)
      let chosen := Tail.choose defaultPolicy us base vs
      let first := Page.Ends.table 0 base vs
      let mut low := first.bytes
      for other in all do
        for u in 0::us do
          low := min low (Page.Ends.table u other vs).bytes
      unless chosen.2.bytes == low do throw <| IO.userError "all layouts"
      for (v,i) in vs.zipIdx do
        unless chosen.2.lookup i == some v do throw <| IO.userError "decoded stamp"
      IO.println s!"{n},{length},{us.length+1},{all.length},{chosen.1},{chosen.2.bytes},{first.bytes},{low},{vs.length}"

end Experiments.MPUseStudy
