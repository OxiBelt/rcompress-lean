import RCompress.Formats.Zstd.Huffman.Reduction.DyadicOptimum

open RCompress Zstd Huffman Alternating Reduction
def main : IO Unit := do
  IO.println "origin,predicted,balanced,dyadic,signed_sparse,same_bytes"
  for n in [0,1,2,4,5,9,10,18,19,31,32,49,50,78,79,121,122,187,188,240] do
    let a : Pairs.Origin := ⟨n%241,by omega⟩
    let ws := Pairs.weights a
    let raw := FSE.Sparse.send true ws
    let some balanced := render Balanced.table ws | throw <| IO.userError "balanced"
    let dense := Dyadic.send ws
    unless raw.length == Power.baseline a && raw.length == balanced.length &&
        raw.length ≤ dense.length && readWeights raw == some (ws,[]) do
      throw <| IO.userError "comparison"
    IO.println s!"{n},{Power.baseline a},{balanced.length},{dense.length},{raw.length},{raw == balanced}"
