import RCompress.Formats.Brotli.Snapshots.PairLanguage

namespace Experiments.MIListStudy

open RCompress Brotli Brotli.Segment Brotli.Snapshots

def run : IO Unit := do
  IO.println "length,shift,ferment,words,validWitnesses,changedPayload"
  for n in [:11] do
    for a in [:4] do
      for b in [:3] do
        let q := (a,b)
        let ps := language n q
        for p in ps do
          let xs := witness n q p
          unless xs.length == n && Snapshots.observe q xs == p && Snapshots.accepts n q p do
            throw <| IO.userError "witness"
        let mut changed := 0
        for seed in [:128] do
          let xs := (List.range n).map fun i => UInt8.ofNat (seed*13+i*i*37+97)
          let p := Snapshots.observe q xs
          let ys := witness n q p
          unless Snapshots.observe q ys == p do throw <| IO.userError "projection"
          if xs != ys then changed := changed+1
        IO.println s!"{n},{a},{b},{ps.length},{ps.length},{changed}"

end Experiments.MIListStudy
