import RCompress.Algorithms.Waves.PreferenceKey

open RCompress.LZ.Wave.Preference.Demo

def main : IO Unit := do
  IO.println "modulus,n,lists,tests,untouched"
  for m in [1,2,3,7,16] do
    for n in [0,1,2,4,8,32] do
      let k := key m
      let mut tests := 0
      let mut kept := 0
      for i in [:29] do
        let x : Item := ⟨i%12,i%5,i⟩
        let ys := sample n 12 (i+1)
        for j in [:m+1] do
          let bucket := UInt64.ofNat j
          let old := k.slice bucket ys
          let changed := k.slice bucket (order.put x ys)
          let hit := k.code x == bucket
          unless changed == (if hit then order.put x old else old) do throw <| IO.userError "slice"
          tests := tests+1
          if !hit then kept := kept+1
      IO.println s!"{m},{n},29,{tests},{kept}"
