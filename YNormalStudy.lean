import RCompress.Formats.Zstd.Reverse.CanonicalLinks

open RCompress Zstd Backward

def main : IO Unit := do
  IO.println "domain,triples,one,two,three,four,raw_keys,normalized"
  for n in [1,2,3,4,8,16] do
    let fields := none :: (List.range' 1 n).map some
    let mut cases := Array.replicate 5 0
    let mut keys := 0
    for x in fields do
      for y in fields do
        for z in fields do
          let q : Cube := ⟨x,y,z⟩
          let codes : List Packed := ([.same,.firstPair,.lastPair,.minus] : List Link).map
            fun k => some (q,k)
          let normalized := (codes.map Backward.pack).eraseDups
          let full := (codes.map Backward.expand).eraseDups
          unless normalized.length == full.length && codes.all (fun p =>
              Backward.expand p == Backward.expand (Backward.pack p)) do
            throw <| IO.userError "collision"
          keys := keys + normalized.length
          let i := normalized.length
          cases := cases.set! i (cases[i]!+1)
    let k := fields.length^3
    IO.println s!"{n},{k},{cases[1]!},{cases[2]!},{cases[3]!},{cases[4]!},{4*k},{keys}"
