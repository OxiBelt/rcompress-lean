import RCompress.Formats.Brotli.Scalars.InverseLimits

open RCompress Brotli Brotli.Scalars

def main : IO Unit := do
  IO.println "source,all,modulus,tested,badNegation,unencodableInverse"
  let inputs : List Bytes := [[65],[192,64],[225,254,11],[240,0,0,0],[65,247,98,128,255]]
  for (xs,i) in inputs.zipIdx do
    for every in [false,true] do
      let m := period every xs
      let mut bad := 0
      let mut missing := 0
      for k in [:65536] do
        let p : Parameter := ⟨k%65536,Nat.mod_lt _ (by decide)⟩
        let q : Parameter := ⟨(65536-k)%65536,Nat.mod_lt _ (by decide)⟩
        let out := Scalars.wire every p xs
        let expected := m == 2097152 && k == 32768
        let fails := Scalars.wire every q out != xs
        let no := (inferShift every out xs).isNone
        unless fails == expected && no == expected do throw <| IO.userError "inverse"
        if fails then bad := bad+1
        if no then missing := missing+1
      IO.println s!"{i},{every},{m},65536,{bad},{missing}"
