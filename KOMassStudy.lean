import RCompress.Formats.Zstd.Huffman.Reduction.PositiveMass

open RCompress Zstd Zstd.FSE Zstd.Huffman.Alternating Zstd.Huffman.Reduction
def main : IO Unit := do
  IO.println "mass,tails,positive,minimum_extra,maximum_extra"
  for n in [1:17] do
    let all := tables n 5
    let mut mixed := 0
    let mut lo := 1024
    let mut hi := 0
    for ps in all do
      let r := count ps
      let total := (putCounts n ps).length
      unless r ≤ n && debt r ≤ total do throw <| IO.userError "floor"
      if r < n then
        unless debt r < total && r < ps.length do throw <| IO.userError "positive"
        mixed := mixed+1
        lo := min lo (total-debt r)
        hi := max hi (total-debt r)
    IO.println s!"{n},{all.length},{mixed},{lo},{hi}"
