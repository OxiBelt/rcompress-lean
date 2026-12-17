import RCompress.Formats.Brotli.Snapshots.Order.PermutationOracle
import RCompress.Formats.Brotli.Snapshots.Order.ExactWidthSum

namespace Experiments.MNRankStudy

open RCompress RCompress.Brotli RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.OrderDP

open RCompress.Brotli.Snapshots.OrderDP.Pages

def run : IO Unit := do
  IO.println "symbols,units,size,orders,widthSum,headers,minimum,selected,excess"
  for n in [2:7] do
    let all := OrderDP.alternatives n
    for u in [1,2,4] do
      let p := 8*u
      for tail in [0,1,p/3,p-1] do
        let len := p*4+tail
        let xs := (List.range len).map fun i =>
          if i%p < p-1 then i/p%n else (i*53+7)%n
        let some result := synthesize n (Page.splitRows p xs) | throw <| IO.userError "admit"
        let selected := Pages.rank result.rev.reverse xs
        let volume := (Page.Ends.widths p selected).sum
        let hdr := Page.Ends.headerBytes u selected
        let size := Page.Ends.cost u selected
        let mut low := size
        for order in all do
          let ranks := Pages.rank order xs
          unless volume ≤ (Page.Ends.widths p ranks).sum && hdr ≤ Page.Ends.headerBytes u ranks do
            throw <| IO.userError "bound"
          low := min low (Page.Ends.cost u ranks)
        if tail == 0 && size != low then throw <| IO.userError "whole pages"
        IO.println s!"{n},{u},{len},{all.length},{volume},{hdr},{low},{size},{size-low}"

end Experiments.MNRankStudy
