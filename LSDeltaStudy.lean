import RCompress.Formats.Brotli.Scalars.SignedAddend

open RCompress Brotli Brotli.Scalars

def main : IO Unit := do
  IO.println "highByte,negative,minimum,maximum,checks"
  for i in [:256] do
    let mut low := 2097152
    let mut high := 0
    for j in [:256] do
      let a := (256*i+j)%65536
      let p : Parameter := ⟨a,Nat.mod_lt _ (by decide)⟩
      let d : Int := if i < 128 then a else Int.ofNat a-65536
      let v := displacement p
      for m in [128,2048,65536,2097152] do
        unless v%m == (d % (Int.ofNat m)).toNat && v%m == addend a%m do
          throw <| IO.userError "displacement"
      low := min low v
      high := max high v
    IO.println s!"{i},{decide (i ≥ 128)},{low},{high},1024"
