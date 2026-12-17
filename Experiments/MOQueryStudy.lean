import RCompress.Formats.Brotli.Snapshots.Order.ActivationCount

namespace Experiments.MOQueryStudy

open RCompress RCompress.Brotli RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.OrderDP

open RCompress.Brotli.Snapshots.OrderDP.Pages

open RCompress.Brotli.Snapshots.OrderDP.Pages.Zeta

def run : IO Unit := do
  IO.println "labels,levels,queries,computed,steps,allCells,skipped"
  for n in [:17] do
    let direct := queries n
    let fast := lookups n
    let work := ((List.range (bits n)).map (fun d => 2^d)).sum
    unless direct == fast && fast ≤ 2^n && (n == 0 || work < 2*n) do
      throw <| IO.userError "mask count"
    IO.println s!"{n},{bits n},{direct},{fast},{work},{2^n},{2^n-fast}"

end Experiments.MOQueryStudy
