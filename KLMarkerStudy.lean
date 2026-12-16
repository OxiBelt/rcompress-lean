import RCompress.Formats.Zstd.Huffman.Pairs.LengthMarker

open RCompress Zstd.Huffman Zstd.Huffman.Pairs

def main : IO Unit := do
  IO.println "symbols,wire,valid_last,invalid_last,short_valid,long_valid"
  for n in [0,1,2,3,4,5,6,7,126,127,128,129,1023,1024,131071,131072] do
    let p := Array.replicate (n/2) (37 : UInt8)
    let mut yes := 0
    for i in [:256] do
      let bs := p.push (UInt8.ofNat i)
      let test := checkArray n bs
      if n < 256 then
        unless test == (Pairs.read 113 n bs.toList).isSome do throw <| IO.userError "byte"
      if test then yes := yes+1
      unless !checkArray n (bs.push 1) do throw <| IO.userError "long"
    unless yes == (if n%2 = 0 then 1 else 16) && !checkArray n p do
      throw <| IO.userError "admission"
    IO.println s!"{n},{p.size+1},{yes},{256-yes},0,0"
