import RCompress.Formats.Brotli.Scalars.InverseCriterion

open RCompress Brotli Brotli.Scalars

def main : IO Unit := do
  IO.println "modulus,mode,tests,oneStep,missing,invalidGuess"
  for xs in ([[128,129],[65,255,252],[192,33,65],[224,65,66,70],[240,65,66,67]] : List Bytes) do
    for every in [false,true] do
      let m := period every xs
      let mut bad := 0
      let mut rejected := 0
      for i in [:65536] do
        let p : Parameter := ⟨i%65536,Nat.mod_lt _ (by decide)⟩
        let out := wire every p xs
        let q := negate p
        let back := wire every q out
        if back != xs then bad := bad+1
        if (inferShift every out xs).isNone then rejected := rejected+1
      unless bad == rejected && bad == (if m == 2097152 then 1 else 0) do throw <| IO.userError "inverse"
      IO.println s!"{m},{every},65536,{65536-bad},{rejected},{bad}"
