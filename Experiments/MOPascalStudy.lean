import RCompress.Formats.Brotli.Snapshots.Order.BitPopulation

namespace Experiments.MOPascalStudy

open RCompress RCompress.Brotli RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.OrderDP

open RCompress.Brotli.Snapshots.OrderDP.Pages

open RCompress.Brotli.Snapshots.OrderDP.Pages.Zeta

def run : IO Unit := do
  IO.println "labels,rank,cells,binomial,reflected,active"
  for n in [:17] do
    let mut buckets := Array.replicate (n+2) 0
    for m in [:2^n] do
      let r := (List.range n).countP (fun k => m.testBit k)
      buckets := buckets.modify r Nat.succ
    for r in [:n+2] do
      let found := buckets[r]?.getD 0
      let predicted := binom n r
      let mirror := if r ≤ n then binom n (n-r) else 0
      unless predicted == found && found == mirror && (n > 8 || Zeta.population n r == found) do
        throw <| IO.userError "rank histogram"
      let hot := (List.range (bits n)).any fun i => 2^i == r
      IO.println s!"{n},{r},{found},{predicted},{mirror},{hot}"

end Experiments.MOPascalStudy
