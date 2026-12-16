import RCompress.Formats.Deflate.Coupled.LateLiteral

open RCompress LZ Deflate Deflate.Learned Deflate.Coupled
def main : IO Unit := do
  IO.println "byte,trained_bits,trained_bytes,three_bits,four_bits,minimum_bytes"
  for i in [241:256] do
    let x := UInt8.ofNat i
    let ts := [Token.lit x]
    let ref := trained ts
    let price := if i ≥ 249 then taller.bitCount ts else 0
    let actual := wider.raw ts
    unless wider.bitCount ts == 94 && actual.length == 12 && inflate 1 actual == some [x] &&
        (i < 249 || price == 93 && inflate 1 (taller.raw ts) == some [x]) do
      throw <| IO.userError "late"
    IO.println s!"{i},{ref.bitCount ts},{(ref.raw ts).length},{price},{wider.bitCount ts},{actual.length}"
