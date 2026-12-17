import RCompress.Formats.Brotli.Snapshots.Order.MaskInstall

namespace Experiments.MTInstallStudy

open RCompress RCompress.Brotli RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.OrderDP

open RCompress.Brotli.Snapshots.OrderDP.Pages

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail.Prune

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail.Prune.Ranges

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail.Prune.Ranges.Scored

def run : IO Unit := do
  IO.println "symbols,positions,payload,raw,allowed,reads"
  for n in [1,2,4,7,9,17] do
    for len in [0,1,9,17,65,129,260,32769] do
      let vs := (List.range len).map fun i => UInt64.ofNat (i%n*11)
      let a := Scored.install .delayed defaultPolicy vs
      let b := Scored.install .immediate defaultPolicy vs
      let ref := Ranges.install defaultPolicy vs
      let legal := vs.eraseDups.length ≤ 16 && len ≤ 32768
      unless a.bytes == b.bytes && a.bytes == ref.bytes && a.bytes ≤ 8*len &&
          (legal || a.bytes == 8*len) do throw <| IO.userError "storage"
      for (v,i) in vs.zipIdx do
        unless a.get i == some v && b.get i == some v do throw <| IO.userError "stamp"
      unless (a.get len).isNone && (b.get len).isNone do throw <| IO.userError "end"
      IO.println s!"{vs.eraseDups.length},{len},{a.bytes},{8*len},{legal},{2*(len+1)}"

end Experiments.MTInstallStudy
