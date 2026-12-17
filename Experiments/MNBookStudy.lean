import RCompress.Formats.Brotli.Snapshots.Order.PermutationOracle
import RCompress.Formats.Brotli.Snapshots.Order.AlphabetBridge

namespace Experiments.MNBookStudy

open RCompress RCompress.Brotli RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.OrderDP

open RCompress.Brotli.Snapshots.OrderDP.Pages

def run : IO Unit := do
  IO.println "symbols,unit,words,orders,uniform,optimal,worst,readbacks"
  for n in [1:7] do
    let book := (List.range n).map fun j => UInt64.ofNat (j*29+7)
    for u in [1,2,4] do
      let xs := (List.range (8*u*4)).map (fun i => (i/(2*u)+3*i/n)%n)
      let vs := (List.range xs.length).map fun i => (book[i%n]?).getD 0
      let ys := vs.take n ++ (xs.drop n).map (getLabel book)
      let ids := Palette.ranks book ys
      let some chosen := Pages.synthesize n (Page.splitRows (8*u) ids)
        | throw <| IO.userError "supported"
      let winner := Page.Ends.table u (arrange book chosen.rev.reverse) ys
      let uniform := (Page.Ends.table 0 book ys).bytes
      let mut high := winner.bytes
      for order in alternatives n do
        let row := Pages.arrange book order
        let physical := Page.Ends.table u row ys
        unless winner.bytes ≤ physical.bytes && uniform == (Page.Ends.table 0 row ys).bytes do
          throw <| IO.userError "physical"
        high := max high physical.bytes
      for (y,i) in ys.zipIdx do
        unless winner.lookup i == some y do throw <| IO.userError "output"
      IO.println s!"{n},{u},{ys.length},{(alternatives n).length},{uniform},{winner.bytes},{high},{ys.length}"

end Experiments.MNBookStudy
