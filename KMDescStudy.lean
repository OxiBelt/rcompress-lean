import RCompress.Formats.Zstd.Huffman.Alternating.DescriptionMinimum

open RCompress Wire Zstd Zstd.FSE Zstd.Huffman
def main : IO Unit := do
  IO.println "log,mass0,count_bytes,weights,single_symbol,tagged_bytes,accepted"
  for log in [5,6] do
    for m in [1:2^log] do
      let d : Description := ⟨log,[Int.ofNat m,Int.ofNat (2^log-m)]⟩
      let mixed := [2,3,15,31,97,128,255].map (fun n => (n,false))
      let edges := if m == 1 then [165,166,167,168,199,200,201,255].map (fun n => (n,true)) else []
      for (n,single) in mixed++edges do
        let ws := if single then List.replicate n 0 else (List.range n).map (fun i => (i/3+i/5+i)%2)
        let body := writeDuo (build d.log d.weights) ws
        let some payload := body | throw <| IO.userError "tree"
        let needed := 1+d.bytes.length+payload.length
        match compressedWeights d ws with
        | none =>
          unless needed ≥ 129 do throw <| IO.userError "lost"
          IO.println s!"{log},{m},{d.bytes.length},{n},{single},{needed},false"
        | some raw =>
          unless raw.length == needed && needed ≤ 128 &&
              readWeights (raw++[17,255]) == some (ws,[17,255]) do
            throw <| IO.userError "encoding"
          IO.println s!"{log},{m},{d.bytes.length},{n},{single},{needed},true"
