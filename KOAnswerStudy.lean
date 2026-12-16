import RCompress.Formats.Zstd.Huffman.Reduction.GlobalMinima

open RCompress Zstd Huffman Alternating Reduction
def main : IO Unit := do
  IO.println "alphabet,origins,methods,present,total_bytes,verified"
  for k in [:4] do
    let ms := menu k
    let answer := ledger ms
    let mut present := 0
    let mut totalBytes := 0
    for (row,i) in answer.zipIdx do
      if k ≤ 2 then
        unless row == select ms (target i) do throw <| IO.userError "ledger"
      if let some (p,n) := row then
        let some v := p.send (target i) | throw <| IO.userError "emit"
        unless v.length == n && readWeights v == some (target i,[]) do
          throw <| IO.userError "spelling"
        present := present+1
        totalBytes := totalBytes+n
    IO.println s!"{k},{answer.length},{ms.length},{present},{totalBytes},true"
