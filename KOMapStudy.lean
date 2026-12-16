import RCompress.Formats.Zstd.Huffman.Reduction.ObservedProjection

open RCompress Zstd Zstd.FSE Zstd.Huffman.Alternating Zstd.Huffman.Reduction
def main : IO Unit := do
  IO.println "log,tail_mass,tails,same_projected,changed_full"
  for log in [5,6] do
    for m in [1:11] do
      let x := Int.ofNat (2^log-m-7)
      let all := tables m 4
      let mut changed := 0
      for p in all do
        let q := arrange m (count p) 0
        let u := placements log (x::7::p)
        let v := placements log (x::7::q)
        unless u.map (Prod.map id visible) == v.map (Prod.map id visible) do
          throw <| IO.userError "projection"
        if u != v then changed := changed+1
      IO.println s!"{log},{m},{all.length},{all.length},{changed}"
