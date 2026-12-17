import RCompress.Formats.Brotli.Snapshots.Order.SummaryArea

namespace Experiments.MSGridStudy

open RCompress RCompress.Brotli RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.OrderDP

open RCompress.Brotli.Snapshots.OrderDP.Pages

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail.Prune

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail.Prune.Ranges

def run : IO Unit := do
  IO.println "budget,rows,rectangle,divisorSum,bucket,charge,slack"
  for m in [0,1,2,3,4,7,8,9,16,31,63,64,65,127,128,129,255,256,257,511,1024] do
    for q in [1,2,3,4,8,16,32,64,128,256,512,1024] do
      let j := 2*q-1
      let actual := Ranges.grid m j
      let measured := Ranges.pairs m j
      let d := measured - Ranges.pairs m (q-1)
      unless actual == measured && d ≤ m do throw <| IO.userError "pair rectangle"
      IO.println s!"{m},{j},{actual},{measured},{q},{d},{m-d}"

end Experiments.MSGridStudy
