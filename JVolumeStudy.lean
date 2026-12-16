import RCompress.Algorithms.Waves.ProbeFactorial

open RCompress.LZ.Wave.Joint.Probe Normal

def main : IO Unit := do
  IO.println "n,permutations,forms,keys_per_catalogue,checked"
  for n in [:13] do
    let f := factorial n
    let verify := n ≤ 8
    if verify then
      let qs := orders n
      unless qs.length == f && qs.all (fun z => z.length == n) do
        throw <| IO.userError "factorial"
    IO.println s!"{n},{f},{f+1},{f*n},{decide verify}"
