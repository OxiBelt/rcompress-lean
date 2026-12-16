import RCompress.Formats.Zstd.Huffman.Alternating.CompleteCost

open RCompress Wire Zstd Zstd.Huffman Zstd.Huffman.Alternating

def main : IO Unit := do
  IO.println "variant,header,stream,output,remaining"
  let xs := (List.range 24).map (fun i => Pairs.restore 1 (i%16))
  let v := Pairs.forward 1 xs
  for (payload,id) in [Example.shorter,Example.longer].zipIdx do
    let header := Example.field payload
    let some (b,rest) := readBook (header++v) | throw <| IO.userError "book"
    unless b.widths == Pairs.widths 1 && rest == v &&
        readStream b.alphabet xs.length rest == some xs do throw <| IO.userError "same"
    IO.println s!"{id},{header.length},{v.length},{xs.length},{rest.length}"
