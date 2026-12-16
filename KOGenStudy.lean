import RCompress.Formats.Zstd.Huffman.Reduction.BinaryMenu

open RCompress Zstd Zstd.FSE Zstd.Huffman.Alternating Zstd.Huffman.Reduction
def main : IO Unit := do
  IO.println "log,reservations,tables,valid,with_both,max_slots"
  for d in [5,6] do
    let ms := atLog d
    for r in [:11] do
      let mut tables := 0
      let mut valid := 0
      let mut both := 0
      let mut maxSlots := 0
      for p in ms do
        let .normalized desc := p | throw <| IO.userError "method"
        let ps := desc.weights
        if count (ps.drop 2) != r then continue
        tables := tables+1
        maxSlots := max maxSlots ps.length
        unless ps.length ≤ 12 && massAt ps 1 > 0 && fit (2^d) ps do
          throw <| IO.userError "distribution"
        if decide (multiple ps) then
          valid := valid+1
          if massAt ps 0 > 0 then both := both+1
      IO.println s!"{d},{r},{tables},{valid},{both},{maxSlots}"
