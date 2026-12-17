import RCompress.Formats.Brotli.Snapshots.Order.OptimumCell

namespace Experiments.MTCellsStudy

open RCompress RCompress.Brotli RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.OrderDP

open RCompress.Brotli.Snapshots.OrderDP.Pages

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail.Prune

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail.Prune.Ranges

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail.Prune.Ranges.Scored

def run : IO Unit := do
  IO.println "labels,pages,cap,orderChecks,scores,leftPrior,leftLast,rightPrior,rightLast"
  for n in [0,1,2,4,7,8,9] do
    for count in [0,1,16,65,255,256] do
      let xs := (List.range count).map fun i => OrderDP.members n ((i*37+1)%2^n)
      let f := Family.mk xs (OrderDP.members n (3%2^n))
      for cap in [0,4096] do
        let bank := f.prepare Zeta.units 3 cap n
        for k in [Aim.sum,Aim.body,Aim.two] do
          let c := Scored.root bank k
          let o := bank.assign k
          unless c.rev.reverse == o && c.total == objective (f.target n k) o do
            throw <| IO.userError "root"
        let a := Scored.left n count (Scored.root bank .sum).total
        let b := Scored.right n count (Scored.root bank .body).total
        unless a == f.point (bank.assign .sum) && b == f.point (bank.assign .body) do
          throw <| IO.userError "derived point"
        IO.println s!"{n},{f.pages},{cap},{3},{3},{a.prior},{a.last},{b.prior},{b.last}"

end Experiments.MTCellsStudy
