import RCompress.Formats.Zstd.Huffman.Alternating.PriceWitnesses

open RCompress Zstd.Huffman Zstd.Huffman.Alternating
def main : IO Unit := do
  IO.println "origin,log,zero_mass,one_mass,bytes,ties"
  let methods := menu 2
  for a in List.finRange 241 do
    let ws := Pairs.weights a
    let v := small a
    let some (b,t) := readBook (v++[7,5,6]) | throw <| IO.userError "header"
    unless b.widths == Pairs.widths a && b.depth == 4 && t == [7,5,6] do
      throw <| IO.userError "shape"
    let all := bids methods ws
    let some (.normalized d,n) := all.minOn? Prod.snd | throw <| IO.userError "method"
    unless n == v.length do throw <| IO.userError "size"
    let ties := all.countP (fun p => p.2 == n)
    IO.println s!"{a.val},{d.log},{d.weights[0]!},{d.weights[1]!},{n},{ties}"
