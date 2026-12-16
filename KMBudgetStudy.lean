import RCompress.Formats.Zstd.Huffman.Alternating.SearchCardinality

open RCompress Zstd.Huffman.Alternating
def main : IO Unit := do
  IO.println "slots,count,coarse_limit,binary_only,ratio_floor"
  for k in [2:13] do
    let v := sizes 64 k
    let n := v[32]!+v[64]!
    let coarse := 34^k+66^k
    let tiny := (tables 32 2).length+(tables 64 2).length
    unless n ≤ coarse && tiny ≤ n do throw <| IO.userError "count bound"
    IO.println s!"{k},{n},{coarse},{tiny},{n/tiny}"
