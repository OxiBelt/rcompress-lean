import RCompress.Formats.Brotli.Snapshots.Order.ShortOracle

namespace Experiments.MPCheckStudy

open RCompress RCompress.Brotli RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.OrderDP

open RCompress.Brotli.Snapshots.OrderDP.Pages

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail

def run : IO Unit := do
  IO.println "symbols,unit,size,orders,calls,minimum,selected,widthOnly,extra"
  for n in [2:7] do
    for u in [1,2,4] do
      let p := 8*u
      for tail in [0,1,p/3,p-1] do
        let len := p*4+tail
        let xs := (List.range len).map fun i =>
          if i%p < p-1 then i/p%n else (i*53+7)%n
        let some ans := orderFor defaultPolicy n u xs | throw <| IO.userError "guard"
        let some initial := synthesize n (Page.splitRows p xs) | throw <| IO.userError "old"
        let old := emitted u xs initial.rev.reverse
        let selected := emitted u xs ans.order
        let optimum := emitted u xs (brute n u xs)
        unless selected == optimum && selected ≤ old do throw <| IO.userError "oracle"
        if n == 5 && u == 4 && len == 129 then
          unless old == 35 && selected == 24 do throw <| IO.userError "regression"
        IO.println s!"{n},{u},{len},{(alternatives n).length},{ans.trace.length},{optimum},{selected},{old},{old-selected}"

end Experiments.MPCheckStudy
