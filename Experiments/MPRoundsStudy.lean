import RCompress.Formats.Brotli.Snapshots.Order.ShortWork

namespace Experiments.MPRoundsStudy

open RCompress RCompress.Brotli RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.OrderDP

open RCompress.Brotli.Snapshots.OrderDP.Pages

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail

def run : IO Unit := do
  IO.println "labels,priorPages,tail,requests,visits,choices,tablesBytes,extra"
  for n in [0,1,2,3,4,5,8,9,12,15,16] do
    for k in [1,16,128] do
      let ps := (List.range k).map fun i => OrderDP.members n ((i*29+i*i)%2^n)
      for t in [1,4,16] do
        let f := Family.mk ps (if n == 0 then [] else List.replicate t (n-1))
        let bank := f.prepare Zeta.units 1 131072 n
        let x := (f.schedule n 2).run bank.assign
        let calls := x.trace.length
        let count := Family.visits n x
        let edges := Family.choices n x
        unless calls ≥ 1 && calls ≤ 3 && (calls != 3 || (n > 8 && k+1 > 8 && t < 16)) &&
            (n == 0 || t < 16 || calls == 1) && count == calls*2^n &&
            edges == calls*(n*2^n/2) do throw <| IO.userError "work"
        IO.println s!"{n},{k},{f.terminal.length},{calls},{count},{edges},{4*2^n},{bank.prior.extra}"

end Experiments.MPRoundsStudy
