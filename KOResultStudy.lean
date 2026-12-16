import RCompress.Formats.Zstd.Huffman.Reduction.FullCompare

open RCompress Zstd Zstd.Huffman Zstd.Huffman.Alternating Zstd.Huffman.Reduction
def main : IO Unit := do
  IO.println "origin,balanced,special,all,first_count,second_count,same_as_optimal_wire"
  for a in List.finRange 241 do
    let fast := fastHeader a
    let full := Reduction.header a
    let z := coefficient (group a)
    unless fast.length == full.length && fast.length ≥ 5 && fast.length ≤ 14 &&
        readWeights fast == some (Pairs.weights a,[]) do throw <| IO.userError "price"
    IO.println s!"{a.val},{Power.baseline a},{fast.length},{full.length},{z},{32-z},{fast == full}"
