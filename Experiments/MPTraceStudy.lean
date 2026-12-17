import RCompress.Formats.Brotli.Snapshots.Order.TraceRequests

namespace Experiments.MPTraceStudy

open RCompress RCompress.Brotli RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.OrderDP

open RCompress.Brotli.Snapshots.OrderDP.Pages

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail

def run : IO Unit := do
  IO.println "pages,unit,tail,first,second,third,selected,requests"
  for k in [0,1,2,6,14,15,30] do
    let ps := [[0,1],List.range 8] ++ List.replicate k (List.range 9)
    for u in [2,4] do
      for t in [1,2,4,6,8,8*u] do
        let f := Family.mk ps (List.replicate t 8)
        let a := f.prepare Zeta.units 3 4096 9
        let z := (f.schedule 9 u).run a.assign
        let left := f.price u (a.assign .sum)
        let right := f.price u (a.assign .body)
        let middle := f.price u (a.assign .two)
        let cost := f.price u z.order
        unless cost == min (min left right) middle && z.trace == [Aim.sum,.body,.two].take z.trace.length &&
            z.trace.length > 0 do throw <| IO.userError "request trace"
        if k == 14 && u == 2 && t == 4 then
          unless left == 137 && right == 137 && cost == 136 && z.trace.length == 3 do
            throw <| IO.userError "middle required"
        IO.println s!"{f.pages},{u},{t},{left},{right},{middle},{cost},{z.trace.length}"

end Experiments.MPTraceStudy
