import RCompress.Formats.Brotli.Snapshots.Order.AscendingUnits

namespace Experiments.MRNextStudy

open RCompress RCompress.Brotli RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.OrderDP

open RCompress.Brotli.Snapshots.OrderDP.Pages

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail.Prune

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail.Prune.Ranges

def run : IO Unit := do
  IO.println "positions,periods,scale,passes,slots,attempts,rejections,price"
  for n in [0,1,17,33,129,260,512,1025] do
    let xs := (List.range n).map fun i => (i/17+3*i)%5
    for k in [0,1,2,3,4,7,8,9,15,16,31,32,127,128,129] do
      let cursor := Ranges.run defaultPolicy 5 xs k
      let ref := Prune.sweep independent defaultPolicy 5 xs (Ranges.upto k)
      let m := ref.cost
      unless ref == cursor.state && cursor.doubles == k.log2 &&
          cursor.table.masks.size == (n+7)/8 && cursor.table.width == 2^k.log2 do
        throw <| IO.userError "prefix"
      IO.println s!"{n},{k},{cursor.table.width},{cursor.doubles},{cursor.table.masks.size},{m.solved},{m.rejected},{ref.best.bytes}"

end Experiments.MRNextStudy
