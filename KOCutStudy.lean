import RCompress.Formats.Zstd.Huffman.Reduction.DropSymbol

open RCompress Zstd Zstd.FSE Zstd.Huffman Zstd.Huffman.Alternating Zstd.Huffman.Reduction
def main : IO Unit := do
  IO.println "log,mass0,previous,smaller,same,violations"
  for d in [5,6] do
    for m in [12,25,29,30,31] do
      let desc : Description := ⟨d,[Int.ofNat m,Int.ofNat (2^d-m)]⟩
      let vs := row (.normalized desc)
      let mut shorter := 0
      let mut same := 0
      let mut tested := 0
      for (left,right) in vs.zip vs.tail do
        let some w := right | continue
        let some u := left | throw <| IO.userError "monotone domain"
        unless u ≤ w do throw <| IO.userError "price"
        tested := tested+1
        if u == w then same := same+1 else shorter := shorter+1
      IO.println s!"{d},{m},{tested},{shorter},{same},0"
