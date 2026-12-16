import RCompress.Formats.Zstd.Huffman.Reduction.MaximumHeader

open RCompress Zstd Huffman Alternating Reduction
def main : IO Unit := do
  IO.println "suffix,header,leaves,whole_read,short_read"
  for n in [:32] do
    let xs := List.replicate n (255 : UInt8)
    let some (b,r) := readBook (last++xs) | throw <| IO.userError "missing"
    let short := (readBook last.dropLast).isSome
    unless b.widths == Pairs.widths 240 && b.depth == 4 && r == xs && !short do
      throw <| IO.userError "counter"
    IO.println s!"{n},{last.length},{b.widths.count 4},true,{short}"
