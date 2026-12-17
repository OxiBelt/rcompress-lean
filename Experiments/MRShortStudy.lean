import RCompress.Formats.Brotli.Snapshots.Order.CachedWidths

namespace Experiments.MRShortStudy

open RCompress RCompress.Brotli RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.OrderDP

open RCompress.Brotli.Snapshots.OrderDP.Pages

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail.Prune

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail.Prune.Ranges

def run : IO Unit := do
  IO.println "length,labels,units,points,short,minimum,original,zeroPrices"
  for n in [0,1,7,8,9,15,16,17,33,68,127,129,260,512,1025] do
    for k in [1,2,7,16] do
      let xs := (List.range n).map fun i => ((i/13)*71+i%3)%k
      let mut bank := Ranges.seedRow xs
      let mut partialCount := 0
      let mut zeroPrices := 0
      let mut best := Page.charge xs
      let mut points := 0
      for u in [1:Ranges.groups xs+3] do
        let f := family u xs
        let q := Ranges.charge bank k n u
        let p := Ranges.hint bank k u f.earlier.length
        unless p == Prune.floor k f && q == Prune.estimate k u f && q ≤ Page.Ends.cost u xs do
          throw <| IO.userError "terminal estimate"
        if f.terminal.length < 8*u then partialCount := partialCount+1
        if q == 0 then zeroPrices := zeroPrices+1
        points := points+f.pages
        best := min best q
        bank := Ranges.update bank u
      IO.println s!"{n},{k},{Ranges.groups xs+2},{points},{partialCount},{best},{Page.charge xs},{zeroPrices}"

end Experiments.MRShortStudy
