import RCompress.Formats.Zstd.Huffman.Reduction.FixedTableTrimming

open RCompress Zstd Huffman Alternating Reduction
def main : IO Unit := do
  IO.println "endpoint,origins,cap,minimum,maximum,reversals"
  for j in List.finRange 10 do
    let p := Method.normalized (selected j)
    let vs := (row p).take ((stop j).val+1)
    let mut prior := 0
    let mut first := 1000
    for v in vs do
      let some n := v | throw <| IO.userError "lost quote"
      unless prior ≤ n && n ≤ expected j do throw <| IO.userError "monotone"
      prior := n
      first := min first n
    IO.println s!"{(stop j).val},{vs.length},{expected j},{first},{prior},0"
