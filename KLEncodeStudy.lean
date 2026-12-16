import RCompress.Formats.Zstd.Huffman.Pairs.LiteralStream

open RCompress Zstd.Huffman Zstd.Huffman.Pairs
def main : IO Unit := do
  IO.println "origin,input,pairs,marker_byte,compressed"
  for a in ([0,1,48,113,114,128,240] : List Origin) do
    for n in [0,1,2,3,4,15,16,17,255,256,257,1023,1024,1025,4096,131071,131072] do
      let xs := (List.range n).map (fun i => restore a ((i+3*i/11)%16))
      let v := forward a xs
      unless v.length == n/2+1 && (n > 4096 || v == Pairs.encode a xs) do
        throw <| IO.userError "source order"
      let expected := if n%2 == 1 then pair 0 1 else 1
      unless v.getLast? == some expected do throw <| IO.userError "marker"
      IO.println s!"{a.val},{n},{n/2},{expected.toNat},{v.length}"
