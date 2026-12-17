import RCompress.Formats.Brotli.Snapshots.Order.CompleteSweep

namespace Experiments.MQAllStudy

open RCompress RCompress.Brotli RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.OrderDP

open RCompress.Brotli.Snapshots.OrderDP.Pages

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail.Prune

def run : IO Unit := do
  IO.println "labels,positions,periods,books,checked,minimum,chosen,screened,requests"
  for k in [1:6] do
    for length in [9,17,25,47,71] do
      let base := (List.range k).map fun i => UInt64.ofNat (97*i)
      let vs := (List.range length).map fun i =>
        getLabel base (if i < k then i else (i/8+i%2)%k)
      let us := Tail.periods length
      let x := propose independent defaultPolicy us base vs
      let y := Prune.make independent defaultPolicy us base vs
      let books := (alternatives k).map (arrange base)
      let mut low := 10000
      for other in books do
        for u in 0::us do
          let trial := Page.Ends.table u other vs
          low := min low trial.bytes
      unless y.bytes == low do throw <| IO.userError "period oracle"
      IO.println s!"{k},{length},{us.length},{books.length},{books.length*(us.length+1)},{low},{y.bytes},{x.cost.rejected},{x.cost.calls}"

end Experiments.MQAllStudy
