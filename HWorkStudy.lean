import RCompress.Algorithms.Waves.PreferenceGrouping

open RCompress.LZ.Wave Preference.Demo

def main : IO Unit := do
  IO.println "inputs,groups,modulus,direct,local,saved,remaining"
  for n in [8,32,64,128] do
    for groups in [1,7,37,211] do
      let xs := sample n groups 8
      let ref := order.cost xs
      let kept := (order.prune xs).length
      for m in [1,2,8,32,256] do
        let k := key m
        let amount := (k.meter xs).2
        unless amount == (k.tag.meter xs.zipIdx).2 && amount ≤ ref &&
            (m != 1 || amount == ref) do throw <| IO.userError "work"
        IO.println s!"{n},{groups},{m},{ref},{amount},{ref-amount},{kept}"
