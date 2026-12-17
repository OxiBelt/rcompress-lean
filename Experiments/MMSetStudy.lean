import RCompress.Formats.Brotli.Snapshots.Order.OrdinalSet

namespace Experiments.MMSetStudy

open RCompress RCompress.Brotli RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.OrderDP

def run : IO Unit := do
  IO.println "labels,keys,members,subsets,contained"
  for n in [:17] do
    let mut count := 0
    let mut checked := 0
    let mut included := 0
    for m in [:2^n] do
      let xs := OrderDP.members n m
      unless OrderDP.key xs == m && OrderDP.key (xs.reverse ++ xs) == m do
        throw <| IO.userError "key"
      count := count+xs.length
      for other in [0,2^n-1,m/2,m/3,(17*m+3)%2^n] do
        let ys := OrderDP.members n other
        let has := xs.all ys.contains
        unless has == ((m &&& other) == m) do throw <| IO.userError "subset"
        checked := checked+1
        if has then included := included+1
    IO.println s!"{n},{2^n},{count},{checked},{included}"

end Experiments.MMSetStudy
