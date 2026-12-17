import RCompress.Formats.Brotli.Snapshots.Order.EarlierSubset

namespace Experiments.MMReduceStudy

open RCompress RCompress.Brotli RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.OrderDP

def run : IO Unit := do
  IO.println "labels,entries,moves,descents,reorders"
  for n in [:17] do
    let mut count := 0
    let mut changes := 0
    for m in [:2^n] do
      let xs := OrderDP.members n m
      for x in xs do
        let j := OrderDP.drop m x
        let ys := OrderDP.members n j
        unless j < m && ys == xs.erase x && key (xs.reverse.erase x) == j &&
            key (x::ys) == m do throw <| IO.userError "transition"
        if x::ys != xs then changes := changes+1
        count := count+1
    unless count == n*2^n/2 do throw <| IO.userError "volume"
    IO.println s!"{n},{2^n},{count},{count},{changes}"

end Experiments.MMReduceStudy
