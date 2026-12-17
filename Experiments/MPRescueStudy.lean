import RCompress.Formats.Brotli.Snapshots.Order.ShortBuilder

namespace Experiments.MPRescueStudy

open RCompress RCompress.Brotli RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.OrderDP

open RCompress.Brotli.Snapshots.OrderDP.Pages

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail

def run : IO Unit := do
  IO.println "symbols,rows,small,power,all,raw,reads"
  for k in [1,2,5,8,17,31] do
    for n in [0,1,17,65,129,260,32769] do
      let vs := (List.range n).map fun i => UInt64.ofNat (((if k > 16 then i else i/13+i%2)%k)*65537)
      let a := Tail.install defaultPolicy (fun _ => Tail.powers) vs
      let b := Tail.install defaultPolicy Tail.periods vs
      unless b.bytes ≤ a.bytes && a.bytes ≤ n*8 do throw <| IO.userError "budget"
      let spill := n > 32768 || vs.eraseDups.length > 16
      if spill && b.bytes != 8*n then throw <| IO.userError "fallback"
      for (v,i) in vs.zipIdx do
        unless a.get i == some v && b.get i == some v do throw <| IO.userError "row"
      unless (a.get n).isNone && (b.get n).isNone do throw <| IO.userError "limit"
      IO.println s!"{vs.eraseDups.length},{n},{!spill},{a.bytes},{b.bytes},{8*n},{2*(n+1)}"

end Experiments.MPRescueStudy
