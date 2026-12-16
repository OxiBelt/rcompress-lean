import RCompress.Formats.Zstd.Huffman.Reduction.TailNormal

open RCompress Zstd Zstd.FSE Zstd.Huffman.Reduction
def main : IO Unit := do
  IO.println "mass,reserved,rows,slots,min_bits,first_cost,last_cost,best_position"
  for n in [:65] do
    for r in [:min 10 n+1] do
      let moves := List.range (r+1)
      let prices := moves.map (fun i => (putCounts n (arrange n r i)).length)
      let expected := r+if n == r then 0 else 1
      for k in moves do
        let ps := arrange n r k
        unless ps.length == expected && count ps == r && Huffman.Alternating.fit n ps do
          throw <| IO.userError "normal"
      let best := prices.min?.getD 0
      IO.println s!"{n},{r},{moves.length},{expected},{best},{prices.headD 0},{prices.getLast?.getD 0},{prices.idxOf best}"
