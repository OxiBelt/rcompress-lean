import RCompress.Formats.Zstd.Huffman.Alternating.TableMenu

open RCompress Zstd Zstd.FSE Zstd.Huffman Zstd.Huffman.Alternating

def main : IO Unit := do
  IO.println "case,log,counts,weights,admitted,encoded,bytes"
  let tables : List Description := [⟨5,[31,1]⟩,⟨5,[31,-1]⟩,⟨6,[1,63]⟩,⟨5,[30,0,2]⟩,
    ⟨5,[25,7]⟩,⟨5,[32]⟩,⟨5,[29,1]⟩,⟨5,[1,32]⟩,⟨5,[-2,30]⟩,⟨4,[10,6]⟩,
    ⟨7,[64,64]⟩,⟨5,[31,1,0]⟩,⟨5,List.replicate 11 0 ++ [31,1]⟩]
  for (d,i) in tables.zipIdx do
    for ws in [[],[0],[0,1],[0,2],[1,2],[2,0,0],[0,0],[1,1],List.replicate 255 0,
        List.replicate 256 0] do
      let raw := render d ws
      unless quote d ws == raw.map List.length do throw <| IO.userError "quote"
      if let some v := raw then
        unless readWeights v == some (ws,[]) do throw <| IO.userError "weights"
      IO.println s!"{i},{d.log},{d.weights.length},{ws.length},{decide (Eligible d ws)},{raw.isSome},{(raw.getD []).length}"
