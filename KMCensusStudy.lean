import RCompress.Formats.Zstd.Huffman.Alternating.HistogramSize

open RCompress Zstd.Huffman.Alternating

def main : IO Unit := do
  IO.println "slots,mass,rows,methods,valid_descriptions"
  for k in [1:13] do
    let a := sizes 64 k
    for m in [32,64] do
      let n := a[m]?.getD 0
      if k ≤ 3 then
        unless n == (tables m k).length do throw <| IO.userError "count"
      IO.println s!"{k},{m},{a.size},{n},{n-k}"
