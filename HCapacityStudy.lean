import RCompress.Algorithms.Waves.PreferenceGroups

open RCompress.LZ.Wave Preference Preference.Demo

def main : IO Unit := do
  IO.println "n,modulus,largest,pairs,calls,ordinal_bound,maximum_calls,maximum_ordinals"
  for n in [8,32,64,128,256] do
    for m in [1,3,8,32,256] do
      let k := (key m).tag
      let xs := (sample n 137 9).zipIdx
      let mut top := 0
      let mut pairs := 0
      for i in [:m] do
        let count := (k.slice (UInt64.ofNat i) xs).length
        top := max top count
        pairs := pairs+count*(count-1)
      let amount := (k.meter xs).2
      let visits := k.inspections xs
      unless pairs == k.pairs xs && amount ≤ pairs && pairs ≤ n*(top-1) &&
          visits ≤ n*top do throw <| IO.userError "limit"
      IO.println s!"{n},{m},{top},{pairs},{amount},{visits},{n*(top-1)},{n*top}"
