import RCompress.Formats.Zstd.Huffman.Reduction.SweepMinimum

open RCompress Zstd Zstd.Huffman Zstd.Huffman.Alternating Zstd.Huffman.Reduction
def main : IO Unit := do
  IO.println "menu,origin,admitted,minimum,stable"
  let methods := menu 2
  for (ps,i) in [[],[Method.plain],methods,methods.reverse,methods++methods].zipIdx do
    for j in [0,1,3,17,30,48,61,91,97,113,114,156,210,240] do
      let ws := target j
      let answer := reduceAt ps ws
      unless answer == select ps ws do throw <| IO.userError "ties"
      let m := answer.map Prod.snd |>.getD 0
      IO.println s!"{i},{j},{(bids ps ws).length},{m},true"
