import RCompress.Formats.Zstd.Huffman.Reduction.CandidateCount

open RCompress Zstd.Huffman.Alternating Zstd.Huffman.Reduction
def main : IO Unit := do
  IO.println "log,unreduced,reduced,ratio_floor,direct"
  let counts := sizes 64 12
  for d in [5,6] do
    let n := counts[2^d]!
    let m := cardinality d
    unless (atLog d).length == m do throw <| IO.userError "cardinality"
    IO.println s!"{d},{n},{m},{n/m},0"
  unless reduced.length == 23821 do throw <| IO.userError "menu"
  let total := counts[32]!+counts[64]!+1
  IO.println s!"both,{total},{reduced.length},{total/reduced.length},1"
