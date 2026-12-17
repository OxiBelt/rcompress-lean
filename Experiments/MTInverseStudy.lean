import RCompress.Formats.Brotli.Snapshots.Order.AnchorDecoding

namespace Experiments.MTInverseStudy

open RCompress RCompress.Brotli RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.OrderDP

open RCompress.Brotli.Snapshots.OrderDP.Pages

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail.Prune

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail.Prune.Ranges

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail.Prune.Ranges.Scored

def run : IO Unit := do
  IO.println "labels,prior,orders,leftMax,rightMax,thirdMax,differentWidths"
  for n in [:8] do
    for b in [0,1,2,5,8] do
      let pages := (List.range b).map fun j => OrderDP.members n ((j*7+3*j*j+17)%2^n)
      let f := Family.mk pages (OrderDP.members n ((b*13+1)%2^n))
      let orders := alternatives n
      let mut l := 0
      let mut r := 0
      let mut t := 0
      let mut widths := #[]
      let weights := f.target n .sum
      let weightR := f.target n .body
      let weightC := f.target n .two
      let price := fun (g : Reward) => (Array.range (2^n)).map g
      let sum := price weights
      let body := price weightR
      let center := price weightC
      for o in orders do
        let a := objective (fun i => sum[i]?.getD 0) o
        let y := objective (fun i => body[i]?.getD 0) o
        let c := objective (fun i => center[i]?.getD 0) o
        let q := f.point o
        unless Scored.left n b a == q && Scored.right n b y == q do
          throw <| IO.userError "coordinates"
        if !widths.contains q.last then widths := widths.push q.last
        l := max l a
        r := max r y
        t := max t c
      IO.println s!"{n},{b},{orders.length},{l},{r},{t},{widths.size}"

end Experiments.MTInverseStudy
