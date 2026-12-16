import RCompress.Formats.Zstd.Huffman.Pairs.FlatWindow
import RCompress.Formats.Zstd.Huffman.Alternating.RivalPrices

open RCompress Zstd Zstd.Huffman Zstd.Huffman.Alternating
def main : IO Unit := do
  IO.println "origin,weights,direct,balanced,biased,signed_unit,accuracy_six"
  let ps : List Method := [.plain,.normalized ⟨5,[16,16]⟩,.normalized ⟨5,[28,4]⟩,
    .normalized ⟨5,[31,-1]⟩,.normalized ⟨6,[61,3]⟩]
  for a in List.finRange 241 do
    let ws := Pairs.weights a
    let mut cells := [toString ws.length,toString a.val]
    for p in ps do
      let val := p.price ws
      let bytes := p.send ws
      unless val == bytes.map List.length do throw <| IO.userError "loss"
      if let some out := bytes then
        unless readWeights (out++[77]) == some (ws,[77]) do throw <| IO.userError "description"
      cells := (val.map toString |>.getD "-")::cells
    IO.println (String.intercalate "," cells.reverse)
