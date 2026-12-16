import RCompress.Formats.Zstd.Huffman.Pairs.RelativeCodes

open RCompress Wire Zstd.Huffman Zstd.Huffman.Pairs
def main : IO Unit := do
  IO.println "origin,live,missing,min_numeral,max_numeral"
  for a in List.finRange 241 do
    let b := book a
    let mut count := 0
    for i in [:256] do
      let x := UInt8.ofNat i
      let w := b.alphabet.word i
      if Inside a x then
        count := count+1
        unless w == high 4 (i-a.val) && restore a (offset a x) == x do
          throw <| IO.userError "ordinal"
      else if !w.isEmpty then throw <| IO.userError "absent"
    unless count == 16 do throw <| IO.userError "leaves"
    IO.println s!"{a.val},{count},{256-count},0,15"
