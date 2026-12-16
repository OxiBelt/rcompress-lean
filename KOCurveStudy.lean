import RCompress.Formats.Zstd.Huffman.Reduction.OriginOrder

open RCompress Zstd.Huffman Zstd.Huffman.Reduction
def main : IO Unit := do
  IO.println "bytes,origins,first,last"
  let mut prior := 0
  let mut sizes := #[]
  for a in List.finRange 241 do
    let n := price a
    unless prior ≤ n && n ≤ 36 do throw <| IO.userError "order"
    prior := n
    sizes := sizes.push n
  for n in [1:37] do
    let xs := (List.range 241).filter (fun i => sizes[i]? == some n)
    if xs.isEmpty then continue
    let last := xs.getLast?.getD 0
    let first := xs.headD 0
    unless xs.length == last+1-first do throw <| IO.userError "interval"
    IO.println s!"{n},{xs.length},{first},{last}"
