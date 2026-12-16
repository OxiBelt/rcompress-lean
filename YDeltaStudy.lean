import RCompress.Formats.Zstd.Reverse.AnchorWeights

open RCompress Zstd Zstd.Quotient Zstd.Seq Backward.Anchor

def main : IO Unit := do
  IO.println "n,trials,changed_bits,changed_bytes,hidden,bit_saving,byte_saving"
  for n in [1:11] do
    let mut count := 0
    let mut changed := 0
    let mut visible := 0
    let mut bits := 0
    let mut bytes := 0
    for i in [:512] do
      let qs := (List.range n).map fun j => Sequence.mk ((i+17*j)%45) 1 (3+(i+5*j)%201)
      let vs := (List.range n).map fun j => 1+(i+j)%3
      let ws := (List.range n).map fun j => 4+(i*j+7*i+j)%1110
      let a := tally (retag qs vs)
      let b := tally (retag qs ws)
      unless a.state == b.state && a.bits + offsetPrice ws == b.bits + offsetPrice vs &&
          sectionSize a ≤ sectionSize b do throw <| IO.userError "separation"
      count := count+1
      if a.bits < b.bits then changed := changed+1
      if sectionSize a < sectionSize b then visible := visible+1
      bits := bits+b.bits-a.bits
      bytes := bytes+sectionSize b-sectionSize a
    IO.println s!"{n},{count},{changed},{visible},{changed-visible},{bits},{bytes}"
