import RCompress.Formats.Brotli.Snapshots.SmallWeight
import RCompress.Formats.Brotli.Snapshots.DeferredRejection

namespace Experiments.MJSkipStudy

open RCompress Brotli Brotli.Segment Brotli.Snapshots

open RCompress.Brotli.Snapshots.Ordinal

def run : IO Unit := do
  let t := Ordinal.get (Ordinal.compile 31)
  IO.println "length,state,attempts,success,failed,readsFailed,maxReads"
  for n in [:32] do
    let row := Snapshots.counts n
    for j in [:12] do
      let q := Snapshots.state j
      let endPos := Snapshots.read row q
      let high := if n < 10 then endPos else 17
      let extra := [endPos/2,endPos-1,endPos,endPos+1,endPos*2,2^64-1]
      let trials := List.range high ++ extra
      let mut valid := 0
      let mut invalid := 0
      let mut late := 0
      let mut peak := 0
      for k in trials do
        let answer := Ordinal.traverse t n q k
        unless answer.1 == unrank t n q k && answer.1.isSome == (k < endPos) do
          throw <| IO.userError "domain"
        peak := max peak answer.2
        if answer.1.isSome then valid := valid+1
        else
          invalid := invalid+1
          late := late+answer.2
      IO.println s!"{n},{j},{trials.length},{valid},{invalid},{late},{peak}"

end Experiments.MJSkipStudy
