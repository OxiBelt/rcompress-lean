import RCompress.Formats.Zstd.Joint.ResidualProfile

open RCompress LZ Wave Zstd Zstd.Joined Stored Stored.Compact

def main : IO Unit := do
  IO.println "single,prior,literal_run,layouts,largest_value,used_bits"
  for u in [false,true] do
    for i in [0,1,31,32,4096,65536,131072] do
      for n in [0,1,7,31,127] do
        let suffix := List.replicate n (Token.lit 0)
        let mut top := 0
        let streams := [suffix,Token.copy 1 4 :: suffix,
          suffix ++ [.copy 3 5,.lit 1,.copy 2 4]]
        for ts in streams do
          let position := atRow u i ts
          let bits := Packed.pack position
          unless Packed.unpack i bits == position && bits.toNat == Packed.value position do
            throw <| IO.userError "packed"
          top := max top bits.toNat
        IO.println s!"{u},{i},{n},{streams.length},{top},{top.log2+1}"
