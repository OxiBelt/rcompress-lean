import RCompress.Formats.Brotli.Snapshots.Order.AdditionCount

namespace Experiments.MOSumStudy

open RCompress RCompress.Brotli RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.OrderDP

open RCompress.Brotli.Snapshots.OrderDP.Pages

open RCompress.Brotli.Snapshots.OrderDP.Pages.Zeta

def run : IO Unit := do
  IO.println "labels,cells,passes,bitTests,adds,queries,queryFractionPPM,bumpFreePageThreshold"
  for n in [:17] do
    let mut countWrites := 0
    for k in [:n] do
      let byColumn := writes n k
      unless byColumn*2 == 2^n do throw <| IO.userError "column size"
      countWrites := countWrites + byColumn
    let a := additions n
    let q := queries n
    unless a == countWrites && 2*a == n*2^n && a == moves n do throw <| IO.userError "transfers"
    let threshold := if q == 0 then 0 else a/q+1
    if q > 0 && !(q*threshold > a && q*(threshold-1) ≤ a) then throw <| IO.userError "threshold"
    IO.println s!"{n},{2^n},{n},{n*2^n},{a},{q},{1000000*q/2^n},{threshold}"

end Experiments.MOSumStudy
