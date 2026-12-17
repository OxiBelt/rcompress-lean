import RCompress.Formats.Brotli.Snapshots.Order.PermutationOracle
import RCompress.Formats.Brotli.Snapshots.Order.AlignedPages

namespace Experiments.MNFlatStudy

open RCompress RCompress.Brotli RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.OrderDP

open RCompress.Brotli.Snapshots.OrderDP.Pages

def run : IO Unit := do
  IO.println "symbols,units,pages,orders,initial,minimum,maximal,bytes,header"
  for n in [1:7] do
    let all := alternatives n
    for u in [1,2,3,8] do
      let p := 8*u
      for blocks in [0,1,2,4,8] do
        let xs := (List.range (blocks*p)).map fun j =>
          if j%p < p-2 then (j/p*7+1)%n else (j+j/p)%n
        let some cell := Pages.synthesize n (Page.splitRows p xs) | throw <| IO.userError "size"
        let best := Pages.rank cell.rev.reverse xs
        let cost := Page.Ends.cost u best
        let mut lo := 1000000
        let mut hi := 0
        for order in all do
          let amount := Page.Ends.cost u (Pages.rank order xs)
          lo := min lo amount
          hi := max hi amount
        let physical := Page.Ends.build u best
        unless physical.bytes == cost && cost == lo do throw <| IO.userError "optimal"
        let before := Page.Ends.cost u xs
        IO.println s!"{n},{u},{blocks},{all.length},{before},{lo},{hi},{physical.bytes},{physical.index.bytes.size}"

end Experiments.MNFlatStudy
