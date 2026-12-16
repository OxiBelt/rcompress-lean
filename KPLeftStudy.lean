import RCompress.Formats.Zstd.Templates.PriceStarts

open RCompress Zstd Zstd.Huffman Zstd.Huffman.Reduction

def main : IO Unit := do
  IO.println "band,first,last,price,actual_low,actual_high"
  for g in List.finRange 10 do
    let a := beginAt g
    let b := stop g
    let n := (fastHeader a).length
    let m := (fastHeader b).length
    unless n == m && m == expected g do throw <| IO.userError "endpoints"
    IO.println s!"{g.val},{a.val},{b.val},{expected g},{n},{m}"
