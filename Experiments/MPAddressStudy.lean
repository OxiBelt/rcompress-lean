import RCompress.Formats.Brotli.Snapshots.Pages.EndpointPair
import RCompress.Formats.Brotli.Snapshots.Order.PartialSize

namespace Experiments.MPAddressStudy

open RCompress RCompress.Brotli RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.OrderDP

open RCompress.Brotli.Snapshots.OrderDP.Pages

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail

def run : IO Unit := do
  IO.println "labels,unit,length,permutations,minimum,maximum,lookups"
  for k in [1,2,4,7,9] do
    let labels := List.range k
    for u in [1,2,4] do
      for n in [0,1,8*u-1,8*u,8*u+1,129,260] do
        let xs := (List.range n).map fun i => (i*i*17+i/3+7)%k
        let f := family u xs
        let orders := (List.range k).map fun i => labels.drop i ++ labels.take i
        let mut best := 10000
        let mut worst := 0
        for order in orders do
          let ids := rank order xs
          let built := Page.Ends.build u ids
          unless built.bytes == f.price u order do throw <| IO.userError "physical bytes"
          for (x,i) in ids.zipIdx do
            unless built.lookup i == some x do throw <| IO.userError "rank"
          unless (built.lookup n).isNone do throw <| IO.userError "past end"
          best := min best built.bytes
          worst := max worst built.bytes
        IO.println s!"{k},{u},{n},{k},{best},{worst},{k*(n+1)}"

end Experiments.MPAddressStudy
