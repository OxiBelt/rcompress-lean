import RCompress.Formats.Zstd.Huffman.Alternating.DirectBoundary

open RCompress Wire Zstd.Huffman Zstd.Huffman.Alternating
def main : IO Unit := do
  IO.println "weights,bytes,variants,expected"
  for n in [1:129] do
    let ws := (List.range n).map (fun i => i%16)
    let packed := directWeights ws
    let mut count := 0
    for v in [:16] do
      let other := packed.modify (packed.length-1) (fun x => x ^^^ UInt8.ofNat v)
      if readWeights (other++[9,81]) == some (ws,[9,81]) then count := count+1
    let expected := if n%2 == 0 then 1 else 16
    unless count == expected && packed.length == bytesDirect ws do
      throw <| IO.userError "nibbles"
    IO.println s!"{n},{packed.length},{count},{expected}"
