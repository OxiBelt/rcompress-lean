import RCompress.Formats.Zstd.Joint.KeyGreedy

open RCompress Zstd.Joined.Stored.Compact.Layout Plane Examples

def main : IO Unit := do
  IO.println "first,remaining,orders,best_reads_10,best_reads_8,best_batches_8"
  for (p,index) in Plane.all.zipIdx do
    let orders := Plane.menu.filter (fun ps => ps.head? == some p)
    let row := orders.map (fun ps => costs 4 [eight] ps)
    let primary := (orders.map (bill id [ten])).min?.getD 0
    let few := (row.map Prod.fst).min?.getD 0
    let steps := (row.map Prod.snd).min?.getD 0
    unless orders.all Examples.test do throw <| IO.userError "bounds"
    IO.println s!"{index},{left ten p},{orders.length},{primary},{few},{steps}"
