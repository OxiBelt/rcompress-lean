import RCompress.Formats.Zstd.Huffman.Pairs.ForwardRead

open RCompress Zstd.Huffman Zstd.Huffman.Pairs
def main : IO Unit := do
  IO.println "origin,length,compressed,prior,appended,roundtrip"
  for a in ([0,1,48,128,240] : List Origin) do
    for n in [0,1,2,3,4,5,15,16,17,27,1023,1024,1025,131071,131072] do
      let xs := (List.range n).map (fun i => restore a ((i*i+5*i+7)%16))
      let v := forward a xs
      let old := [11,42,255]
      unless readInto a old n v == some (xs++old) && Pairs.read a n v == some xs do
        throw <| IO.userError "scan"
      IO.println s!"{a.val},{n},{v.length},{old.length},{n},true"
