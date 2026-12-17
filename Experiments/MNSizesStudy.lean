import RCompress.Formats.Brotli.Snapshots.Order.PermutationOracle
import RCompress.Formats.Brotli.Snapshots.Order.AlignedMenu

namespace Experiments.MNSizesStudy

open RCompress RCompress.Brotli RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.OrderDP

open RCompress.Brotli.Snapshots.OrderDP.Pages

def run : IO Unit := do
  IO.println "distinct,length,period,validOrders,alternatives,minimum,uniform,checks"
  let us := [1,2,4,8]
  for n in [1:7] do
    let all := alternatives n
    let base := (List.range n).map fun i => UInt64.ofNat (i*37+7)
    for len in [8,16,32,64] do
      let vs := (List.range len).map fun i =>
        getLabel base (if i < n then i else i/8%n)
      let best := Pages.smallest us base vs
      let plain := (Page.Ends.table 0 base vs).bytes
      let mut lo := plain
      let mut count := 0
      for order in all do
        for u in 0::us do
          let actual := Page.Ends.table u (arrange base order) vs
          lo := min lo actual.bytes
          count := count+1
      unless lo == best.2.bytes && (0::us).contains best.1 do throw <| IO.userError "global"
      for (v,i) in vs.zipIdx do
        unless best.2.lookup i == some v do throw <| IO.userError "read"
      IO.println s!"{n},{len},{8*best.1},{all.length},{count},{lo},{plain},{vs.length}"

end Experiments.MNSizesStudy
