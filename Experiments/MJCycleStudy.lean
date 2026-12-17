import RCompress.Formats.Brotli.Snapshots.WeightTable
import RCompress.Formats.Brotli.Snapshots.RejectionCycle

namespace Experiments.MJCycleStudy

open RCompress Brotli Brotli.Segment Brotli.Snapshots

open RCompress.Brotli.Snapshots.Ordinal

open RCompress.Brotli.Snapshots.Ordinal.Peak

def run : IO Unit := do
  let t := Ordinal.values (Ordinal.build 128)
  IO.println "length,blocks,tail,rejection,maximum,slack,checked"
  for n in [:257] do
    let predicted := rejection n
    let maximum := 2*(n-1)
    unless predicted ≤ maximum && Peak.excess n (0,0) == predicted &&
        rejection (n+9) == predicted+14 do throw <| IO.userError "period"
    let mut checked := 0
    if n ≤ 128 then
      let start := Snapshots.total n
      for j in [start,start+17,start+2^512] do
        unless Ordinal.traverse t n (0,0) j == (none,predicted) do
          throw <| IO.userError "price"
        checked := checked+1
    IO.println s!"{n},{n/9},{n%9},{predicted},{maximum},{maximum-predicted},{checked}"

end Experiments.MJCycleStudy
