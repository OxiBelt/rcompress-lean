import RCompress.Formats.Brotli.Snapshots.Order.RangeDecoder

namespace Experiments.MRWriteStudy

open RCompress RCompress.Brotli RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.OrderDP

open RCompress.Brotli.Snapshots.OrderDP.Pages

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail.Prune

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail.Prune.Ranges

def run : IO Unit := do
  IO.println "positions,support,payload,raw,grant,reads,spill"
  for k in [1,2,5,7,9,17] do
    for n in [0,1,16,17,129,260,32769] do
      let vs := (List.range n).map fun i => UInt64.ofNat ((i%k)*37)
      let z := Ranges.install defaultPolicy vs
      let ref := Prune.install independent defaultPolicy Tail.periods vs
      let grant := n ≤ 32768 && vs.eraseDups.length ≤ 16
      unless z.bytes == ref.bytes && z.bytes ≤ n*8 && (grant || z.bytes == n*8) do
        throw <| IO.userError "cache"
      for (v,i) in vs.zipIdx do
        unless z.get i == some v do throw <| IO.userError "raw label"
      unless (z.get n).isNone do throw <| IO.userError "past"
      IO.println s!"{n},{vs.eraseDups.length},{z.bytes},{8*n},{grant},{n+1},{!grant}"

end Experiments.MRWriteStudy
