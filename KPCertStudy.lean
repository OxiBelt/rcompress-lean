import RCompress.Formats.Zstd.Templates.FastPrice

open RCompress Zstd Huffman Reduction
def main : IO Unit := do
  IO.println "start,fee,no_scan,header_bytes,saved"
  for a in List.finRange 241 do
    let some n := Alternating.quote (selected (group a)) (Pairs.weights a)
      | throw <| IO.userError "price"
    let h := fastHeader a
    unless n == bound a && h.length == n && n ≤ Power.baseline a do
      throw <| IO.userError "piecewise"
    IO.println s!"{a.val},{n},{bound a},{h.length},{Power.baseline a-n}"
