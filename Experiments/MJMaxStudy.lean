import RCompress.Formats.Brotli.Snapshots.PeakReads

namespace Experiments.MJMaxStudy

open RCompress Brotli Brotli.Segment Brotli.Snapshots

open RCompress.Brotli.Snapshots.Ordinal

open RCompress.Brotli.Snapshots.Ordinal.Peak

def run : IO Unit := do
  IO.println "bytes,entry,masks,encoderPeak,decoderPeak,attainEncoder,attainDecoder,both"
  for n in [:11] do
    for k in [:12] do
      let q := Snapshots.state k
      let a := peak .encoder n q
      let b := peak .decoder n q
      let ps := language n q
      let mut as := 0
      let mut bs := 0
      let mut both := 0
      for p in ps do
        let (i,j) := costs n q (witness n q p)
        unless i ≤ a && j ≤ b do throw <| IO.userError "envelope"
        if i == a then as := as+1
        if j == b then bs := bs+1
        if i == a && j == b then both := both+1
      unless as > 0 && bs > 0 do throw <| IO.userError "not attained"
      IO.println s!"{n},{k},{ps.length},{a},{b},{as},{bs},{both}"

end Experiments.MJMaxStudy
