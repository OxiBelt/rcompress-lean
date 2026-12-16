import RCompress.Formats.Zstd.Huffman.Reduction.PhysicalQuotes

open RCompress Zstd Huffman Alternating Reduction

def main : IO Unit := do
  IO.println "method,positions,accepted,minimum,maximum"
  let methods : List Method := [.plain,.normalized ⟨5,[25,7]⟩,.normalized ⟨5,[31,-1]⟩,
    .normalized ⟨5,[1,31]⟩,.normalized ⟨5,[0,31,1]⟩,.normalized ⟨5,[32]⟩,
    .normalized ⟨6,[0,0,64]⟩,.normalized ⟨6,[1,63]⟩,.normalized ⟨6,[60,2,0,-1,1]⟩]
  for (p,id) in methods.zipIdx do
    let fees := Reduction.row p
    let exact := (List.finRange 241).map (fun a => p.price (Pairs.weights a))
    unless fees == exact do throw <| IO.userError "prices"
    let valid := fees.filterMap (fun x => x)
    IO.println s!"{id},{fees.length},{valid.length},{valid.min?.getD 0},{valid.max?.getD 0}"
