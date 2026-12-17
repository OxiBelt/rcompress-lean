import RCompress.Formats.Shared.Search.Trade.BinarySetup

namespace Experiments.MACutStudy

open RCompress Brotli Shared Shared.Search Shared.Search.Share Shared.Search.Trade

def run : IO Unit := do
  IO.println "classes,population,eligible,logicalPolicies,proposals,efficient"
  for n in [0,1,2,3,7,16,32,64,128,255] do
    let js := (List.range n).map fun i => Job.mk ⟨[UInt8.ofNat i],.moving true,[]⟩ [(0,i)]
    for w in [0,1,2,128,32768] do
      for eligible in [0,n/2,n] do
        let inputs := (List.range eligible).map fun i => [UInt8.ofNat i,65,65,65,65]
        let t := model w 4 inputs (.moving true)
        let small := Trade.binary t js
        let full := Trade.family t js
        let a := small.solve.map Point.bill
        let b := full.solve.map Point.bill
        unless a.length == b.length && a.all b.contains && a.length ≤ 2 do
          throw <| IO.userError "lost tradeoff"
        IO.println s!"{n},{w},{eligible},{3^n},{small.expand.length},{a.length}"

end Experiments.MACutStudy
