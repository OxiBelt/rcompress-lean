import RCompress.Formats.Brotli.Snapshots.Order.SubsetBounds

namespace Experiments.MMLimitStudy

open RCompress RCompress.Brotli RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.OrderDP

def run : IO Unit := do
  IO.println "labels,cells,filterTests,extensions,expanded,predecessorLabels,objective"
  for n in [:17] do
    let gain := fun x : Nat => (x*131+x%7+19)%251
    let table := OrderDP.fill n gain (2^n)
    let mut count := 0
    let mut expanded := 0
    for (r,k) in table.zipIdx do
      let ns := OrderDP.members n k
      unless key r.rev == k && ns.length == r.rev.length do
        throw <| IO.userError "row"
      count := count+ns.length
      expanded := expanded+r.rev.length
    unless count == n*2^n/2 && count == expanded && table.size == 2^n do
      throw <| IO.userError "cost"
    let best := OrderDP.read table (table.size-1)
    IO.println s!"{n},{table.size},{n*table.size},{count},{expanded},{table.size-1},{best.total}"

end Experiments.MMLimitStudy
