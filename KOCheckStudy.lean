import RCompress.Formats.Zstd.Huffman.Reduction.ThresholdWitnesses

open RCompress Zstd.Huffman Zstd.Huffman.Alternating Zstd.Huffman.Reduction

def main : IO Unit := do
  IO.println "id,first,last,mass_zero,mass_one,target,actual"
  let mut low := 0
  for j in List.finRange 10 do
    let a := stop j
    let some wire := render (selected j) (Pairs.weights a) | throw <| IO.userError "endpoint"
    unless wire.length == expected j && readWeights wire == some (Pairs.weights a,[]) do
      throw <| IO.userError "threshold"
    IO.println s!"{j.val},{low},{a.val},{coefficient j},{32-coefficient j},{expected j},{wire.length}"
    low := a.val+1
  unless low == 241 do throw <| IO.userError "coverage"
