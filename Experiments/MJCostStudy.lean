import RCompress.Formats.Brotli.Snapshots.SmallWeight
import RCompress.Formats.Brotli.Snapshots.RankCost

namespace Experiments.MJCostStudy

open RCompress Brotli Brotli.Segment Brotli.Snapshots

open RCompress.Brotli.Snapshots.Ordinal

open RCompress.Brotli.Snapshots.Ordinal.Peak

def run : IO Unit := do
  let t := Ordinal.get (Ordinal.compile 31)
  IO.println "length,peakRank,peakInverse,baselineInverse,savedMax,attemptsWithBoth"
  for n in [:129] do
    let a := peak .encoder n (0,0)
    let b := peak .decoder n (0,0)
    unless a == encoding n && b == 2*(n-1) do throw <| IO.userError "formula"
    let mut joint := 0
    if n ≤ 31 then
      for side in [Side.encoder,.decoder] do
        let xs := Peak.worst side n (0,0)
        let run := Ordinal.traverse t n (0,0) (rank t (0,0) xs)
        let bill := costs n (0,0) xs
        unless run.2 == bill.2 && run.1.isSome do throw <| IO.userError "replay"
        if bill == (a,b) then joint := joint+1
      if n == 31 then
        unless costs n (0,0) hard == (a,b) && rank t (0,0) hard == 3587655373841 do
          throw <| IO.userError "maximum"
    IO.println s!"{n},{a},{b},{n+a},{n+a-b},{joint}"

end Experiments.MJCostStudy
