import RCompress.Formats.Zstd.Huffman.Alternating.FrequencyOracle

open RCompress Zstd.FSE Zstd.Huffman.Alternating
def main : IO Unit := do
  IO.println "slots,total,valid,dyadic,single_nonzero,negative_unit,with_hole"
  for k in [0:5] do
    let ms := menu k
    let mut valid := 0
    let mut restricted := 0
    let mut single := 0
    let mut rareCount := 0
    let mut holes := 0
    for p in ms do
      let .normalized d := p | continue
      unless d.weights.length ≤ k && fit (2^d.log) d.weights do throw <| IO.userError "domain"
      if !decide (multiple d.weights) then
        single := single+1
        continue
      valid := valid+1
      if d.weights.all (fun x => x ≤ 0 || x.natAbs == 2^x.natAbs.log2) then
        restricted := restricted+1
      if d.weights.contains (-1) then rareCount := rareCount+1
      if d.weights.contains 0 then holes := holes+1
    unless ms.length == 1+valid+single do throw <| IO.userError "methods"
    IO.println s!"{k},{ms.length},{valid},{restricted},{single},{rareCount},{holes}"
