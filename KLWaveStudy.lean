import RCompress.Formats.Zstd.Huffman.Pairs.ParallelPairs

open RCompress Zstd.Huffman Zstd.Huffman.Pairs
def main : IO Unit := do
  IO.println "length,lanes,groups,expanded,trim,accepted_last"
  for n in [0,1,2,3,4,5,6,7,8,9,30,31,32,33,64,128,255,256,257,1023] do
    let xs := (List.range n).map (fun i => restore 144 ((i*9+i/7)%16))
    let raw := forward 144 xs
    let mut accepted := 0
    for t in [:256] do
      let bs := raw.dropLast ++ [UInt8.ofNat t]
      let v := independent 144 n bs
      unless v == Pairs.read 144 n bs do throw <| IO.userError "acceptance"
      if v.isSome then accepted := accepted+1
    for w in [1,2,3,4,5,8,16,32,64] do
      let rows := (List.range ((raw.length+w-1)/w)).map (fun j => (raw.drop (j*w)).take w)
      let full := rows.flatMap (expand 144)
      unless (full.take n).reverse == xs && full.length == raw.length*2 do
        throw <| IO.userError "lane order"
      IO.println s!"{n},{w},{rows.length},{full.length},{full.length-n},{accepted}"
