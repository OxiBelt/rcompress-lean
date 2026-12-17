import RCompress.Formats.Brotli.Snapshots.StablePeaks

namespace Experiments.MJSlowStudy

open RCompress Brotli Brotli.Segment Brotli.Snapshots

open RCompress.Brotli.Snapshots.Ordinal

open RCompress.Brotli.Snapshots.Ordinal.Peak

def run : IO Unit := do
  IO.println "target,start,length,period,increment,matchingStates,mismatches"
  for (side,atLen,period,inc) in [(Side.decoder,4,1,2),(Side.encoder,6,3,5)] do
    let mut prev := rows side 0
    let mut history := #[prev]
    for n in [:256+period] do
      prev := liftRow side n prev
      history := history.push prev
    for n in [:257] do
      let mut same := 0
      for i in [:12] do
        let q := Snapshots.state i
        let a := Snapshots.read (history[n]?.getD #[]) q
        let b := Snapshots.read (history[n+period]?.getD #[]) q
        if b == a+inc then same := same+1
      unless (n < atLen || same == 12) && (n+1 != atLen || same < 12) do
        throw <| IO.userError "threshold"
      IO.println s!"{side == .encoder},{atLen},{n},{period},{inc},{same},{12-same}"

end Experiments.MJSlowStudy
