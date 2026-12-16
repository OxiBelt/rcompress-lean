import RCompress.Algorithms.Waves.PreferenceTable

open RCompress.LZ.Wave Preference Preference.Demo

def main : IO Unit := do
  IO.println "inputs,modulus,allocated_keys,largest_before,largest_after,retained"
  for n in [0,1,3,16,128,512] do
    for m in [1,7,31,512] do
      let k := key m
      let xs := (sample n 89 5).zipIdx
      let bins := k.tag.bins xs
      let mut peak := 0
      let mut largest := 0
      let mut kept := 0
      for i in [:m+1] do
        let address := UInt64.ofNat i
        let old := k.tag.slice address xs
        let actual := Key.read bins address
        unless actual == order.tagged.prune old do throw <| IO.userError "partition"
        peak := max peak old.length
        largest := max largest actual.length
        kept := kept+actual.length
      IO.println s!"{n},{m},{bins.size},{peak},{largest},{kept}"
