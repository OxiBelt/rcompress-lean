import RCompress.Formats.Brotli.Snapshots.Order.PermutationOracle
import RCompress.Formats.Brotli.Snapshots.Order.StableAddress

namespace Experiments.MNWireStudy

open RCompress RCompress.Brotli RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.OrderDP

open RCompress.Brotli.Snapshots.OrderDP.Pages

def run : IO Unit := do
  IO.println "labels,orders,lookups,changed,identical"
  for n in [:8] do
    let base := (List.range n).map fun i => UInt64.ofNat (11*i*i+31)
    let vs := base ++ base.reverse ++ base ++ base
    let xs := Palette.ranks base vs
    let all := OrderDP.alternatives n
    let mut changes := 0
    for order in all do
      let actual := arrange base order
      let ids := Pages.rank order xs
      unless ids == Palette.ranks actual vs && actual.map base.idxOf == order &&
          ids.map (getLabel actual) == vs do throw <| IO.userError "transport"
      if xs != ids then changes := changes+1
    IO.println s!"{n},{all.length},{all.length*vs.length},{changes},{all.length-changes}"

end Experiments.MNWireStudy
