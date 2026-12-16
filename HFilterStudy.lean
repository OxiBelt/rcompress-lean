import RCompress.Algorithms.Waves.PreferenceSlice

open RCompress.LZ.Wave Preference.Demo

def main : IO Unit := do
  IO.println "n,modulus,nonempty,largest,retained"
  for n in [0,1,4,16,64,128] do
    for m in [1,2,3,13,41] do
      let k := key m
      let xs := (sample n 37 21).zipIdx
      let whole := order.tagged.prune xs
      let mut used := 0
      let mut peak := 0
      let mut total := 0
      for i in [:m] do
        let ys := k.tag.slice (UInt64.ofNat i) xs
        let front := order.tagged.prune ys
        unless front == k.tag.slice (UInt64.ofNat i) whole do throw <| IO.userError "locality"
        if !ys.isEmpty then used := used+1
        peak := max peak ys.length
        total := total+front.length
      unless total == whole.length do throw <| IO.userError "total"
      IO.println s!"{n},{m},{used},{peak},{total}"
