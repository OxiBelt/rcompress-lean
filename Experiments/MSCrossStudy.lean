import RCompress.Formats.Brotli.Snapshots.Order.TransferThreshold

namespace Experiments.MSCrossStudy

open RCompress RCompress.Brotli RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.OrderDP

open RCompress.Brotli.Snapshots.OrderDP.Pages

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail.Prune

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail.Prune.Ranges

def run : IO Unit := do
  IO.println "bucket,low,high,plainCheaper,tied,rollingCheaper,minSaving,maxSaving"
  let points := (List.range 26)++[33,65,129,257,513,1025,2049,4097,8193,16385,32769]
  for j in [:points.length-1] do
    let a := (points[j]?).getD 0
    let b := (points[j+1]?).getD 0
    let mut d := 0
    let mut eq := 0
    let mut r := 0
    let mut low := 500000000
    let mut high := 0
    for n in [a:b] do
      let m := Ranges.budget n
      let g := (n+7)/8
      let compact := n + g*(1+3*m.log2) + (2*Ranges.pairs m m-Ranges.correction m)
      let plain := m*n
      if plain < compact then d := d+1 else if compact == plain then eq := eq+1 else r := r+1
      unless decide (compact < plain) == decide (18 ≤ n) do throw <| IO.userError "threshold"
      if n ≤ 32 || n == b-1 then
        unless compact == (rollingCost n).traffic && plain == (plainCost n).traffic do
          throw <| IO.userError "direct count"
      low := min low (plain-compact)
      high := max high (plain-compact)
    IO.println s!"{j},{a},{b-1},{d},{eq},{r},{low},{high}"

end Experiments.MSCrossStudy
