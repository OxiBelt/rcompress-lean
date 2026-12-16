import RCompress.Formats.Deflate.Coupled.ByteOptimum

open RCompress Deflate Deflate.Coupled

def main : IO Unit := do
  IO.println "literal,pair_bits,chosen_bits,training_bits,pair_bytes,chosen_bytes,training_bytes"
  for n in [:256] do
    let x := UInt8.ofNat n
    let ts := [LZ.Token.lit x]
    let training := (Learned.trained ts).bitCount ts
    let bits := Band.bits x
    let pair := Pairs.cost n
    let v := Band.encode x
    let bytes := v.length
    unless bytes == Band.optimum x && bits ≤ pair && bits ≤ training && bits ≤ 100 &&
        (pair+7)/8 ≤ bytes+1 && inflate 1 v == some [x] do
      throw <| IO.userError "optimum"
    IO.println s!"{n},{pair},{bits},{training},{(pair+7)/8},{bytes},{(training+7)/8}"
