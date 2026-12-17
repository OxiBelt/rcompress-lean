import RCompress.Formats.Brotli.Snapshots.Order.AllOrders

namespace Experiments.MQStandardStudy

open RCompress RCompress.Brotli RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.OrderDP

open RCompress.Brotli.Snapshots.OrderDP.Pages

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail.Prune

def run : IO Unit := do
  IO.println "length,symbols,entries,bytes,baseline,reads,raw"
  for k in [1,2,4,7,17] do
    for n in [0,1,12,24,33,64,129,211,32769] do
      let vs := (List.range n).map fun i => UInt64.ofNat ((i%k)*100003)
      let a := Prune.install independent defaultPolicy Tail.periods vs
      let b := Tail.install defaultPolicy Tail.periods vs
      unless a.bytes == b.bytes && a.bytes ≤ 8*n do throw <| IO.userError "payload"
      let support := vs.eraseDups.length
      let raw := support > 16 || n > 32768
      if raw && a.bytes != 8*n then throw <| IO.userError "spill"
      for (v,i) in vs.zipIdx do
        unless a.get i == some v && b.get i == some v do throw <| IO.userError "cache"
      unless (a.get n).isNone && (b.get n).isNone do throw <| IO.userError "bound"
      IO.println s!"{n},{k},{support},{a.bytes},{b.bytes},{2*(n+1)},{raw}"

end Experiments.MQStandardStudy
