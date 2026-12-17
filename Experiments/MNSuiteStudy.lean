import RCompress.Formats.Brotli.Snapshots.Order.MaterializedOrder

namespace Experiments.MNSuiteStudy

open RCompress RCompress.Brotli RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.OrderDP

open RCompress.Brotli.Snapshots.OrderDP.Pages

def run : IO Unit := do
  IO.println "length,distinct,raw,retained,overflow,probes"
  for n in [0,1,7,8,16,17,32,64,128] do
    for count in [1,2,4,8,12,17,32] do
      let vs := (List.range n).map fun i => UInt64.ofNat (29*(i%count)+7)
      let a := Pages.install vs
      let data := vs.toArray
      unless a.bytes ≤ 8*n do throw <| IO.userError "growth"
      for i in [:n+2] do
        unless a.get i == data[i]? do throw <| IO.userError "read"
      let spill := decide (vs.eraseDups.length > 16)
      if spill && a.bytes != 8*n then throw <| IO.userError "spill"
      IO.println s!"{n},{vs.eraseDups.length},{8*n},{a.bytes},{spill},{n+2}"

end Experiments.MNSuiteStudy
