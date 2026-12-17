import RCompress.Formats.Brotli.Snapshots.Order.PowerDiscounts

namespace Experiments.MSOneStudy

open RCompress RCompress.Brotli RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.OrderDP

open RCompress.Brotli.Snapshots.OrderDP.Pages

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail.Prune

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail.Prune.Ranges

def run : IO Unit := do
  IO.println "units,bits,chargedOnce,powerSum,queries,loads"
  for d in [:13] do
    let samples := [2^d-1,2^d,2^d+1,3*2^d/2]
    for m in samples.eraseDups do
      let q := m + Ranges.pairs m m
      let mut one := 0
      let mut scale := 1
      for k in [1:m+1] do
        if k == 2*scale then scale := scale*2
        if scale == k then one := one+m/k+1
      let fast := Ranges.powers m (Wire.Narrow.space m)
      unless one == Ranges.discounts m && one == fast && one ≤ q do
        throw <| IO.userError "power discounts"
      IO.println s!"{m},{Wire.Narrow.space m},{one},{fast},{q},{2*q-one}"

end Experiments.MSOneStudy
