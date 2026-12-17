import RCompress.Formats.Brotli.Snapshots.Order.SupportLoads

namespace Experiments.MSExactStudy

open RCompress RCompress.Brotli RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.OrderDP

open RCompress.Brotli.Snapshots.OrderDP.Pages

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail.Prune

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail.Prune.Ranges

def run : IO Unit := do
  IO.println "bits,inputs,calls,alwaysTwo,reads,zeroBits,peak,maximum"
  for bits in [:13] do
    let low := if bits == 0 then 0 else 2^(bits-1)
    let mut charges := 0
    let mut hits := 0
    let mut errors := 0
    let mut peak := 0
    let mut atPeak := 0
    for m in [low:2^bits] do
      let n := 8*m+1
      let measured := Ranges.requests n
      let d := Ranges.pairs m m
      let correction := Ranges.correction m
      unless measured+correction == 2*d && measured ≤ 2*m*bits do
        throw <| IO.userError "logical read equality"
      charges := charges+measured
      hits := hits+m+d
      errors := errors+correction
      if peak ≤ measured then
        peak := measured
        atPeak := m
    IO.println s!"{bits},{2^bits-low},{hits},{2*hits},{charges},{errors},{peak},{atPeak}"

end Experiments.MSExactStudy
