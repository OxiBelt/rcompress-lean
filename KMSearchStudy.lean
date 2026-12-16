import RCompress.Formats.Zstd.Huffman.Pairs.FlatWindow
import RCompress.Formats.Zstd.Huffman.Alternating.MenuMinimum

open RCompress Zstd Zstd.Huffman Zstd.Huffman.Alternating
def main : IO Unit := do
  let candidates : List Method := [.plain,.normalized ⟨5,[31,-1]⟩,.normalized ⟨5,[25,7]⟩,
    .normalized ⟨6,[61,3]⟩,.normalized ⟨5,[0,1]⟩,.normalized ⟨5,[31,-1]⟩]
  IO.println "entries,origin,admitted,minimum,ties"
  for k in [:candidates.length+1] do
    let methods := candidates.take k
    for a in ([0,1,2,3,11,48,97,112,113,114,118,145,200,240] : List Pairs.Origin) do
      let ws := Pairs.weights a
      let options := methods.filterMap (fun m => m.send ws)
      let actual := options.map List.length
      let answer := Alternating.emit methods ws
      unless answer.map List.length == actual.min? do throw <| IO.userError "menu"
      if let some hd := answer then
        unless options.contains hd && readWeights hd == some (ws,[]) do
          throw <| IO.userError "weight"
        IO.println s!"{k},{a.val},{actual.length},{hd.length},{actual.count hd.length}"
      else IO.println s!"{k},{a.val},0,-,0"
