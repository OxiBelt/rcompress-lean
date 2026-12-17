import RCompress.Formats.Brotli.Snapshots.Order.RewardBound

namespace Experiments.MMBoundStudy

open RCompress RCompress.Brotli RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.OrderDP

def run : IO Unit := do
  IO.println "labels,perStep,entries,score,expected,largestLabel,extraToOverflow"
  for n in [:17] do
    for cost in [0,1,4096,2^24-1] do
      let a := direct.tabulate n (fun _ => cost) (2^n)
      let r := direct.recover n a
      let mut high := 0
      for row in a do
        unless row.label < 16 && row.total ≤ n*cost && row.total < 2^28 do
          throw <| IO.userError "cap"
        high := max high row.label
      unless r.total == n*cost do throw <| IO.userError "tight"
      IO.println s!"{n},{cost},{a.size},{r.total},{n*cost},{high},{2^28-r.total}"

end Experiments.MMBoundStudy
