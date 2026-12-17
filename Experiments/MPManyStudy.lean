import RCompress.Formats.Brotli.Snapshots.Order.AllPeriods

namespace Experiments.MPManyStudy

open RCompress RCompress.Brotli RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.OrderDP

open RCompress.Brotli.Snapshots.OrderDP.Pages

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail

def run : IO Unit := do
  IO.println "symbols,period,length,possible,unit,bytes,dyadicUnit,dyadic,flat,saved"
  for k in [2,3,5,7] do
    for p in [16,24,40,48,56] do
      for tail in [0,3] do
        let n := p*(k+1)+tail
        let vs := (List.range n).map fun i => UInt64.ofNat ((i/p%k)*1031)
        let base := vs.eraseDups
        let units := Tail.periods n
        let a := Tail.choose defaultPolicy units base vs
        let d := Tail.choose defaultPolicy Tail.powers base vs
        let plain := Page.Ends.table 0 base vs
        unless a.2.bytes ≤ d.2.bytes && d.2.bytes ≤ plain.bytes &&
            units.length == (n-1)/8 do throw <| IO.userError "period"
        for (x,i) in vs.zipIdx do
          unless a.2.lookup i == some x && d.2.lookup i == some x do throw <| IO.userError "read"
        IO.println s!"{k},{p},{n},{units.length+1},{a.1},{a.2.bytes},{d.1},{d.2.bytes},{plain.bytes},{d.2.bytes-a.2.bytes}"

end Experiments.MPManyStudy
