import RCompress.Formats.Brotli.Snapshots.Order.GatherTrade

namespace Experiments.MTTradeStudy

open RCompress RCompress.Brotli RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.OrderDP

open RCompress.Brotli.Snapshots.OrderDP.Pages

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail.Prune

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail.Prune.Ranges

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail.Prune.Ranges.Scored

def run : IO Unit := do
  IO.println "labels,positions,seed,periods,solved,early,late,peakEarly,peakLate,winner,frontier"
  for n in [2,3,4,5,6] do
    for len in [25,33,45,65,97,129] do
      for seed in [:24] do
        let xs := (List.range len).map fun i =>
          ((i/(1+seed%11))*(seed+3)+i%((seed%3)+1)+i/(seed+5))%n
        let k := Ranges.budget len
        let q := Scored.audit .delayed defaultPolicy n xs k
        let s := q.cost
        let cap := Ranges.groups xs
        let win := Scored.choose s cap
        unless s.words win ≤ cap && s.traffic win == min s.early s.late do
          throw <| IO.userError "optimal"
        let envelope := if s.early < s.late then
                          (if s.peakEarly == s.peakLate then "early" else "both")
                        else if s.early == s.late && s.peakEarly == s.peakLate then "both" else "late"
        let choice := if win == .immediate then "early" else "late"
        IO.println s!"{n},{len},{seed},{k},{q.cursor.state.cost.solved},{s.early},{s.late},{s.peakEarly},{s.peakLate},{choice},{envelope}"

end Experiments.MTTradeStudy
