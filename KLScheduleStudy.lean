import RCompress.Formats.Zstd.Huffman.Pairs.FourCosts

open RCompress Zstd.Huffman Zstd.Huffman.Pairs

def main : IO Unit := do
  IO.println "n,one_bytes,four_bytes,one_rounds,four_rounds,one_ready,four_first_ready,one_count_fits"
  for n in List.range' 6 35 ++ [63,64,65,255,256,257,1022,1023,1024,1025,131072] do
    let n₄ := physical n
    let n₁ := concurrent n
    let earliest := laneReady n
    let endPos := oneReady n
    unless n₁ ≤ n₄ && n₄ ≤ n₁+1 && ((n₄ == n₁+1) == decide (n%8 ≥ 5)) &&
        (decide (earliest < endPos) == decide (n ≥ 18)) do throw <| IO.userError "comparison"
    IO.println s!"{n},{size n},{fourSize n},{n₁},{n₄},{endPos},{earliest},{decide (n < 1024)}"
