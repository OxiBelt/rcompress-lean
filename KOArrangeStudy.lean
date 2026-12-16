import RCompress.Formats.Zstd.Huffman.Reduction.TailChoice

open RCompress Zstd.FSE Zstd.Huffman.Alternating Zstd.Huffman.Reduction
def main : IO Unit := do
  IO.println "mass,reserved,exact_bits,shortest_length,representative_bits,representative_length"
  for n in [:17] do
    let ts := tables n 5
    for r in [:6] do
      let all := ts.filter (fun ps => count ps == r)
      if all.isEmpty then continue
      let p := choose n r
      let left := (all.map (fun xs => (putCounts n xs).length)).min?.getD 0
      let size := (all.map List.length).min?.getD 0
      let price := (putCounts n p).length
      unless all.contains p && p.length == size && price == left do
        throw <| IO.userError "representative"
      IO.println s!"{n},{r},{left},{size},{price},{p.length}"
