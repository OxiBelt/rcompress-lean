import RCompress.Formats.Brotli.Snapshots.Order.SummaryCharges

namespace Experiments.MSSetupStudy

open RCompress RCompress.Brotli RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.OrderDP

open RCompress.Brotli.Snapshots.OrderDP.Pages

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail.Prune

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail.Prune.Ranges

def run : IO Unit := do
  IO.println "positions,periods,seed,queryReads,updateReads,writes,peakBytes,plain,rolling,smaller"
  for n in (List.range 34)++[64,127,128,129,256,512,1024,2048,4096,8192,16384,32768] do
    let direct := plainCost n
    let cached := rollingCost n
    let m := Ranges.budget n
    let mut doubles := 0
    let mut reads := 0
    let mut w := 1
    let g := (n+7)/8
    for u in [1:m+1] do
      if u == 2*w then
        w := 2*w
        doubles := doubles+1
      for _ in [:Page.amount (8*u) n] do
        reads := reads + (if w == u then 1 else 2)
    unless cached.reads == reads+2*g*doubles && cached.writes == g*(1+doubles) &&
        cached.storage == 2*g && cached.traffic == n+reads+g*(1+3*doubles) do
      throw <| IO.userError "charge mismatch"
    IO.println s!"{n},{m},{cached.ordinals},{reads},{2*g*doubles},{cached.writes},{cached.storage},{direct.traffic},{cached.traffic},{decide (cached.traffic < direct.traffic)}"

end Experiments.MSSetupStudy
