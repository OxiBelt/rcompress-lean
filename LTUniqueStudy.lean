import RCompress.Formats.Brotli.Scalars.MaskIdentity

open RCompress Brotli Brotli.Scalars

def main : IO Unit := do
  let base : List Mask := [.reject,.any,.low7 0,.low7 127,.low11 0,.low11 127,.low11 2047,
    .only 0,.only 127,.only 2047,.only 65535]
  IO.println "left,right,sameMinimum,stepLeft,stepRight,firstWitness"
  for (a,i) in base.zipIdx do
    for (b,j) in base.zipIdx do
      if i ≥ j then continue
      let mut w := 65536
      for k in [:65536] do
        let p : Parameter := ⟨k%65536,Nat.mod_lt _ (by decide)⟩
        if decide (a.Allows p) != decide (b.Allows p) then
          w := k
          break
      unless w < 65536 do throw <| IO.userError "indistinguishable"
      IO.println s!"{i},{j},{a.key == b.key},{a.step},{b.step},{w}"
