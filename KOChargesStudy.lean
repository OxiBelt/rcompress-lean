import RCompress.Formats.Zstd.Huffman.Reduction.CountCharges

open RCompress Zstd.FSE Zstd.Huffman.Reduction
def main : IO Unit := do
  IO.println "remaining,negative,positive_min,positive_max,cutoff"
  for m in [1:65] do
    let neg := charge m (-1)
    let costs := (List.range' 1 m).map (fun x => charge m (Int.ofNat x))
    unless neg == (m+2).log2 && costs.all (fun c => neg ≤ c && c ≤ neg+1) do
      throw <| IO.userError "price"
    IO.println s!"{m},{neg},{costs.min?.getD 0},{costs.max?.getD 0},{cutoff (m+1)}"
