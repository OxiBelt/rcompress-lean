import RCompress.Core.Fields
import RCompress.Formats.Brotli.Snapshots.MaskWitness

namespace Experiments.MIRealStudy

open RCompress Brotli Brotli.Segment Brotli.Snapshots

def run : IO Unit := do
  IO.println "length,shift,ferment,inputs,possible,maskPairs,rejected"
  for n in [:7] do
    let xs := (List.range (5^n)).map fun c =>
      (List.range n).map fun i => ([65,192,224,240,248] : Bytes)[(c/5^i)%5]?.getD 0
    for s in [:4] do
      for f in [:3] do
        let q := (s,f)
        let direct := xs.foldl (fun a x =>
          let p := Snapshots.observe q x
          a.insert (Wire.value p.1 + 2^n*Wire.value p.2)) (∅ : Std.HashSet Nat)
        let mut ok := 0
        for i in [:4^n] do
          let p := (Wire.low n i,Wire.low n (i/2^n))
          unless Snapshots.accepts n q p == direct.contains i do throw <| IO.userError "membership"
          if direct.contains i then ok := ok+1
        unless ok == direct.size && !Snapshots.accepts n q ([true],[]) do
          throw <| IO.userError "domain"
        IO.println s!"{n},{s},{f},{xs.length},{ok},{4^n},{4^n-ok}"

end Experiments.MIRealStudy
