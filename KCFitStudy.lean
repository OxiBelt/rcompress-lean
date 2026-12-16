import RCompress.Formats.Deflate.Coupled.BudgetBand

open RCompress Deflate Deflate.Learned Deflate.Coupled Deflate.Coupled.Band

def main : IO Unit := do
  IO.println "value,bit_lower_bound,byte_lower_bound,trainer_bits,trainer_bytes"
  let mut excluded := 0
  for i in [:256] do
    let x := UInt8.ofNat i
    let ts := [LZ.Token.lit x]
    let m := trained ts
    let b := m.bitCount ts
    let n := (m.raw ts).length
    let lower := if shortIndex i then 92 else if Region i then 93 else 97
    unless b ≥ lower && n == (b+7)/8 do throw <| IO.userError "trainer"
    if lower == 97 then excluded := excluded+1
    IO.println s!"{i},{lower},{(lower+7)/8},{b},{n}"
  unless excluded == 176 do throw <| IO.userError "excluded"
