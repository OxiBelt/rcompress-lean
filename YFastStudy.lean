import RCompress.Formats.Zstd.Reverse.AnchorPlanning

open RCompress LZ Zstd Backward Backward.Anchor Zstd.Seq

def main : IO Unit := do
  IO.println "n,parses,certified,fallback,peak,last_diff,more_bits_same_size"
  for n in [7:12] do
    let mut total := 0
    let mut called := 0
    let mut peak := 0
    let mut changed := 0
    let mut bits := 0
    for i in [:2^n] do
      let v := (List.range n).map fun j => UInt8.ofNat (i/2^j%2)
      for ts in LZ.enumerate Group.limits [] v do
        let qs := asks 0 ts
        let trial := Anchor.choose initial ts
        let ref := freeEnd initial qs
        let paths := assignments initial qs
        let fees := paths.map fun z => Floor.measure ts z.1
        let best := Floor.measure ts trial.1
        unless paths.contains trial && paths.contains ref &&
            fees.min? == some best && Floor.measure ts ref.1 == best do
          throw <| IO.userError "fallback"
        total := total+1
        if (probe initial ts).isNone then called := called+1
        peak := max peak (labels initial qs).length
        if ref.2 != trial.2 then changed := changed+1
        if offsetPrice trial.1 > offsetPrice ref.1 then bits := bits+1
    IO.println s!"{n},{total},{total-called},{called},{peak},{changed},{bits}"
