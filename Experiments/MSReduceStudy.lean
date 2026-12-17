import RCompress.Formats.Brotli.Snapshots.Order.SummaryEnvelope

namespace Experiments.MSReduceStudy

open RCompress RCompress.Brotli RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.OrderDP

open RCompress.Brotli.Snapshots.OrderDP.Pages

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail.Prune

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail.Prune.Ranges

def run : IO Unit := do
  IO.println "bits,inputs,lowerSlack,upperSlack,peakCalls,peakBound,first,last"
  for d in [:13] do
    let lo := if d == 0 then 0 else 2^(d-1)
    let hi := 2^d
    let mut high := 0
    let mut peak := 0
    let mut gapLow := 0
    let mut gapHigh := 0
    for m in [lo:hi] do
      let t := m+Ranges.pairs m m
      let floor := m+(m*m.log2+3)/4
      let upper := m*(1+Wire.Narrow.space m)
      unless floor ≤ t && t ≤ upper do throw <| IO.userError "harmonic"
      high := max high upper
      peak := max peak t
      gapLow := max gapLow (t-floor)
      gapHigh := max gapHigh (upper-t)
    IO.println s!"{d},{hi-lo},{gapLow},{gapHigh},{peak},{high},{lo},{hi-1}"

end Experiments.MSReduceStudy
