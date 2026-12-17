import RCompress.Formats.Brotli.Snapshots.SmallWeight
import RCompress.Formats.Brotli.Snapshots.WorstRejection

namespace Experiments.MJGuardStudy

open RCompress Brotli Brotli.Segment Brotli.Snapshots

open RCompress.Brotli.Snapshots.Ordinal

open RCompress.Brotli.Snapshots.Ordinal.Peak

def run : IO Unit := do
  let t := Ordinal.get (Ordinal.compile 31)
  IO.println "length,arrival,lastIndex,lastCost,worst,excessCases,samePath,upperSlack"
  for n in [:32] do
    let v := Snapshots.counts n
    let top := rows .decoder n
    for k in [:12] do
      let q := Snapshots.state k
      let last := Snapshots.read v q-1
      let path := pathOf t n q last
      let base := Ordinal.traverse t n q last
      let ceiling := Snapshots.read top q
      let mut checked := 0
      for d in [1,2,3,8,2^31,2^64,2^128] do
        let got := Ordinal.traverse t n q (last+d)
        unless got.1.isNone && got.2 == base.2 && base.1.isSome && got.2 ≤ ceiling &&
            pathOf t n q (last+d) == path do throw <| IO.userError "excess"
        checked := checked+1
      IO.println s!"{n},{k},{last},{base.2},{ceiling},{checked},{checked},{ceiling-base.2}"

end Experiments.MJGuardStudy
