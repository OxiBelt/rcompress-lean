import RCompress.Formats.Brotli.Snapshots.Order.CarryDiscount

namespace Experiments.MSShiftStudy

open RCompress RCompress.Brotli RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.OrderDP

open RCompress.Brotli.Snapshots.OrderDP.Pages

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail.Prune

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail.Prune.Ranges

def run : IO Unit := do
  IO.println "bits,inputs,digits,zeroDiscount,peakDiscount,allOnes"
  for d in [:17] do
    let first := if d == 0 then 0 else 2^(d-1)
    let mut total := 0
    let mut peak := 0
    let mut allOnes := 0
    for m in [first:2^d] do
      let z := Ranges.correction m
      let pop := (OrderDP.members d m).length
      unless z+pop == d && Ranges.powers m d == 2*m+z do
        throw <| IO.userError "zeros"
      total := total+z
      peak := max peak z
      if z == 0 then allOnes := allOnes+1
    IO.println s!"{d},{2^d-first},{(2^d-first)*d},{total},{peak},{allOnes}"

end Experiments.MSShiftStudy
