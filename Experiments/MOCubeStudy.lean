import RCompress.Formats.Brotli.Snapshots.Order.PartialCoverage

namespace Experiments.MOCubeStudy

open RCompress RCompress.Brotli RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.OrderDP

open RCompress.Brotli.Snapshots.OrderDP.Pages

open RCompress.Brotli.Snapshots.OrderDP.Pages.Zeta

def run : IO Unit := do
  IO.println "labels,relaxed,accepted,pairs,changed"
  for n in [:9] do
    let labels := List.range n
    for k in [:n+1] do
      let mut total := 0
      let mut changed := 0
      for x in [:2^n] do
        for m in [:2^n] do
          let found := fits k x m
          let oracle := labels.all fun i => if i < k then !x.testBit i || m.testBit i
                                               else x.testBit i == m.testBit i
          unless found == oracle do throw <| IO.userError "bit oracle"
          if found then total := total+1
          if found && x != m then changed := changed+1
      unless total == 3^k*2^(n-k) do throw <| IO.userError "partial cardinality"
      IO.println s!"{n},{k},{total},{4^n},{changed}"

end Experiments.MOCubeStudy
