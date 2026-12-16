import RCompress.Formats.Zstd.Huffman.Pairs.FourLengths

open RCompress Zstd.Huffman Zstd.Huffman.Pairs
def main : IO Unit := do
  IO.println "n,jump,body_end1,body_end2,body_end3,body_end4,field_fits,block_fits"
  for n in List.range' 6 21 ++ [127,128,1023,1024,65535,131071,131072,524275,524276,524277] do
    let w := width n
    let e1 := 6+w
    let e2 := e1+w
    let e3 := e2+w
    let e4 := e3+size (lastCount n)
    unless e4 == fourSize n && e3 < e4 && decide (w < 65536) == decide (n ≤ 524276) do
      throw <| IO.userError "markers"
    IO.println s!"{n},{w},{e1-1},{e2-1},{e3-1},{e4-1},{decide (w < 65536)},{decide (n ≤ 131072)}"
