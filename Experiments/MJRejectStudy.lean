import RCompress.Formats.Brotli.Snapshots.WeightTable
import RCompress.Formats.Brotli.Snapshots.EdgeRejection

namespace Experiments.MJRejectStudy

open RCompress Brotli Brotli.Segment Brotli.Snapshots

open RCompress.Brotli.Snapshots.Ordinal

open RCompress.Brotli.Snapshots.Ordinal.Peak

def run : IO Unit := do
  let t := Ordinal.values (Ordinal.build 128)
  IO.println "length,entry,nextBranches,rejectReads,unconditional,excesses"
  for n in [:129] do
    let v := Snapshots.counts n
    let top := rows .decoder n
    for j in [:12] do
      let q := Snapshots.state j
      let bound := Snapshots.read v q
      let expected := Peak.excess n q
      let high := Snapshots.read top q
      unless expected ≤ high do throw <| IO.userError "upper"
      for i in [bound,bound+1,bound+2^512] do
        unless Ordinal.traverse t n q i == (none,expected) do
          throw <| IO.userError "final path"
      IO.println s!"{n},{j},{(Snapshots.edges n q).length},{expected},{high},3"

end Experiments.MJRejectStudy
