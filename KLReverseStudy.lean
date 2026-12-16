import RCompress.Formats.Zstd.Huffman.Pairs.BackwardPayload

open RCompress Zstd.Huffman Zstd.Huffman.Pairs

def main : IO Unit := do
  IO.println "origin,letters,bytes,last,odd"
  for a in List.finRange 241 do
    let b := Pairs.book a
    for n in [0,1,2,15,16,17] do
      let xs := (List.range n).map (fun i => restore a ((7*i+n)%16))
      let raw := Pairs.encode a xs
      unless raw == writeStream b.alphabet xs && readStream b.alphabet n raw == some xs &&
          raw.length == n/2+1 do throw <| IO.userError "stream"
      IO.println s!"{a.val},{n},{raw.length},{(raw.getLast?.getD 0).toNat},{n%2 == 1}"
