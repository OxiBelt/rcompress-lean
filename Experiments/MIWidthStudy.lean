import RCompress.Formats.Brotli.Snapshots.StandaloneMinimum

namespace Experiments.MIWidthStudy

open RCompress Brotli Brotli.Segment Brotli.Snapshots

def run : IO Unit := do
  IO.println "length,shift,ferment,pairs,bits,slots,oracleChecks,excessAtOneLess"
  for n in [:32] do
    let c := Snapshots.counts n
    for i in [:12] do
      let q := Snapshots.state i
      let m := Snapshots.read c q
      let b := Snapshots.bits m
      unless m ≤ 2^b && (b == 0 || m > 2^(b-1)) do throw <| IO.userError "width"
      let mut checked := 0
      if n ≤ 6 then
        for p in language n q do
          let xs := witness n q p
          let index := oracleIndex n q b xs
          unless oracleLookup n q index == p do throw <| IO.userError "inverse"
          checked := checked+1
      IO.println s!"{n},{q.1},{q.2},{m},{b},{2^b},{checked},{m-2^(b-1)}"

end Experiments.MIWidthStudy
