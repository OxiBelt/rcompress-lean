import RCompress.Formats.Zstd.Huffman.Pairs.FlatWindow
import RCompress.Formats.Zstd.Huffman.Alternating.WeightOptimum

open RCompress Zstd Zstd.Huffman Zstd.Huffman.Alternating
def main : IO Unit := do
  IO.println "origin,weights,recovered,dense,slots2,slots3"
  let two := menu 2
  let three := menu 3
  for a in ([0,1,2,3,5,11,31,48,97,113,114,127,145,200,240] : List Pairs.Origin) do
    let ws := Pairs.weights a
    let b := Pairs.book a
    let recov := (b.widths.map (asWidth b.depth)).dropLast
    let dense := Dyadic.send ws
    let some first := Alternating.emit two ws | throw <| IO.userError "two"
    let some next := Alternating.emit three ws | throw <| IO.userError "three"
    unless next.length ≤ first.length && dense.length ≤ 108 && recov == ws do
      throw <| IO.userError "coverage"
    for h in [dense,first,next] do
      let some (got,tail) := readBook (h++[11,22])
        | throw <| IO.userError "wire"
      unless got.widths == b.widths && got.depth == 4 && tail == [11,22] do
        throw <| IO.userError "round trip"
    IO.println s!"{a.val},{ws.length},{recov == ws},{dense.length},{first.length},{next.length}"
