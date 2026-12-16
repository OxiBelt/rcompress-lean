import RCompress.Formats.Zstd.Huffman.Pairs.LaneDecoder

open RCompress Zstd.Huffman Zstd.Huffman.Pairs

def main : IO Unit := do
  IO.println "origin,symbols,wire,variants,accepted,rejected"
  for a in ([0,48,113,240] : List Origin) do
    for n in [6,7,8,9,10,11,12,13,14,15,16,17,31,32,33] do
      let xs := (List.range n).map (fun i => restore a (i%16))
      let raw := parallelWire a xs
      let flips := (List.range raw.length).flatMap (fun i =>
        (List.range 8).map (fun b => raw.modify i (fun u => u ^^^ UInt8.ofNat (2^b))))
      let cases := raw :: raw.dropLast :: (raw++[0]) :: flips
      let mut accepted := 0
      for v in cases do
        let r := decodeFour a n v
        unless r == readFour (Pairs.book a).alphabet n v do throw <| IO.userError "reader"
        if r.isSome then accepted := accepted+1
      IO.println s!"{a.val},{n},{raw.length},{cases.length},{accepted},{cases.length-accepted}"
