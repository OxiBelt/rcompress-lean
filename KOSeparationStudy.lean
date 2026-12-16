import RCompress.Formats.Zstd.Huffman.Reduction.DyadicSeparation

open RCompress Zstd Huffman Reduction

def main : IO Unit := do
  IO.println "origin,power_limit,proven_cap,actual,minimum_saving,saved"
  let mut total := 0
  let mut strict := 0
  for a in List.finRange 241 do
    let n := (fastHeader a).length
    let base := Power.baseline a
    unless n ≤ bound a && bound a ≤ base do throw <| IO.userError "price"
    total := total+base-n
    if n < base then strict := strict+1
    IO.println s!"{a.val},{base},{bound a},{n},{base-bound a},{base-n}"
  unless total ≥ 2299 && strict ≥ 223 do throw <| IO.userError "summary"
