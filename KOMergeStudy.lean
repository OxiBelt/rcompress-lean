import RCompress.Formats.Zstd.Huffman.Reduction.TailMinimum

open RCompress Zstd Zstd.FSE Zstd.Huffman.Alternating Zstd.Huffman.Reduction

def main : IO Unit := do
  IO.println "mass,distributions,improved,saved_bits,slots_removed"
  for n in [1:17] do
    let ps := tables n 5
    let mut strict := 0
    let mut bits := 0
    let mut removed := 0
    for p in ps do
      let r := count p
      let price := (putCounts n p).length
      let compact := ((List.range (r+1)).map (arrange n r)).minOn
        (fun q => (putCounts n q).length) (by simp)
      let cost := (putCounts n compact).length
      unless compact.length ≤ p.length && cost ≤ price && count compact == r &&
          fit n compact do throw <| IO.userError "normal"
      if cost < price then strict := strict+1
      bits := bits+(price-cost)
      removed := removed+(p.length-compact.length)
    IO.println s!"{n},{ps.length},{strict},{bits},{removed}"
