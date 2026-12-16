import RCompress.Formats.Zstd.Joint.ResidualRadix

open RCompress LZ Wave Zstd Zstd.Joined Stored Compact

def main : IO Unit := do
  IO.println "uniform,prior,literal_radix,sequence_radix,layouts,maximum,distinct"
  for u in [false,true] do
    for i in [0,1,3,31,32,127,128,4096,65535,65536,98304,131040] do
      let mut values : List Nat := []
      let mut baseline : List Nat := []
      for n in [0,1,2,15,16,29] do
        for tail in [[],[Token.copy 1 3],[.copy 2 5,.lit 0,.copy 1 4]] do
          let ts := List.replicate n (.lit 0) ++ tail
          let x := atRow u i ts
          let b := Radix.pack u x
          unless i+ts.length ≤ 131072 && Radix.unpack u i b == x &&
              b.toNat == Radix.value u x do throw <| IO.userError "radix"
          values := b.toNat::values
          baseline := Packed.value x :: baseline
      unless values.eraseDups.length == baseline.eraseDups.length do
        throw <| IO.userError "collision"
      let a := Radix.slots (litKind u) i
      let b := Radix.slots .sequences (i/3)
      IO.println s!"{u},{i},{a},{b},{values.length},{values.max?.getD 0},{values.eraseDups.length}"
