import RCompress.Formats.Zstd.Huffman.Pairs.StreamInversion

open RCompress Zstd.Huffman Zstd.Huffman.Pairs
def main : IO Unit := do
  IO.println "origin,declared,trials,accepted,unchanged"
  for a in ([0,1,48,113,114,177,240] : List Origin) do
    let b := Pairs.book a
    for n in [:7] do
      let mut accepted := 0
      for i in [:256] do
        let raw := [UInt8.ofNat (i+17),UInt8.ofNat i]
        let fast := Pairs.read a n raw
        unless fast == readStream b.alphabet n raw do throw <| IO.userError "reader"
        if fast.isSome then accepted := accepted+1
      IO.println s!"{a.val},{n},256,{accepted},true"
