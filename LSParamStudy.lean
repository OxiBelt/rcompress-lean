import RCompress.Formats.Brotli.Scalars.LegalParameters

open RCompress Brotli Brotli.Scalars

def main : IO Unit := do
  IO.println "modulus,step,parameters,distinct,residues,unattainable"
  for m in [1,128,2048,65536,2097152] do
    let k := stride m
    let mut seen := Array.replicate m false
    for p in [:65536] do
      let param : Parameter := ⟨p%65536,Nat.mod_lt _ (by decide)⟩
      let d := displacement param%m
      seen := seen.setIfInBounds d true
      unless decide (Allowed m d) && p%k == d%65536 do throw <| IO.userError "residue"
    let mut possible := 0
    for d in [:m] do
      unless seen[d]! == decide (Allowed m d) do throw <| IO.userError "hole"
      if seen[d]! then possible := possible+1
    unless possible == k do throw <| IO.userError "coverage"
    IO.println s!"{m},{k},65536,{possible},{m},{m-possible}"
