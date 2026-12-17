import RCompress.Formats.Brotli.Snapshots.Order.PermutationOracle
import RCompress.Formats.Brotli.Snapshots.Order.SinglePageBound

namespace Experiments.MNWideStudy

open RCompress RCompress.Brotli RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.OrderDP

open RCompress.Brotli.Snapshots.OrderDP.Pages

def run : IO Unit := do
  IO.println "length,units,orders,plainEqual,plainSmaller,largestPremium"
  for n in [0,1,4,7,8,15,16,17,31,32,64] do
    let xs := (List.range n).map fun i => ((i*7+i*i)%5)
    let orders := alternatives 5
    for u in [(n+7)/8,n/8+1,n+1] do
      let mut tied := 0
      let mut premium := 0
      for order in orders do
        let r := Pages.rank order xs
        let a := Page.Ends.quote 0 r
        let b := Page.Ends.quote u r
        unless a ≤ b && (Page.Ends.encode u r).bytes == b do throw <| IO.userError "page"
        if a == b then tied := tied+1
        premium := max premium (b-a)
      IO.println s!"{n},{u},{orders.length},{tied},{orders.length-tied},{premium}"

end Experiments.MNWideStudy
