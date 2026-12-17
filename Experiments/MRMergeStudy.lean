import RCompress.Formats.Brotli.Snapshots.Order.MaskCursor

namespace Experiments.MRMergeStudy

open RCompress RCompress.Brotli RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.OrderDP

open RCompress.Brotli.Snapshots.OrderDP.Pages

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail.Prune

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail.Prune.Ranges

def run : IO Unit := do
  IO.println "labels,positions,prefixes,doubles,scale,changes,calls,bytes"
  for k in [1,2,4,6,9] do
    for len in [0,1,9,17,31,129,255,257,1024] do
      let xs := (List.range len).map fun i => ((i/23)+(i/5)%2)%k
      let mut cursor := Ranges.start k xs
      let mut ref : Prune.State := {best := Prune.plain k xs}
      for j in [:Ranges.groups xs+1] do
        cursor := Ranges.step defaultPolicy k xs j cursor
        ref := Prune.advance independent defaultPolicy k xs ref (j+1)
        unless cursor.state == ref && cursor.doubles == (j+1).log2 &&
            cursor.table.width == 2^cursor.doubles do throw <| IO.userError "state"
      let m := ref.cost
      IO.println s!"{k},{len},{Ranges.groups xs+1},{cursor.doubles},{cursor.table.width},{m.improvements},{m.calls},{ref.best.bytes}"

end Experiments.MRMergeStudy
