import RCompress.Formats.Zstd.Joint.PrefixShape

open RCompress LZ Zstd Zstd.Joined Stored Compact

def main : IO Unit := do
  IO.println "length,paths,shapes,legal_count,box_count"
  for n in [:12] do
    let v := List.replicate n (0 : UInt8)
    let paths := LZ.enumerate Group.limits [] v
    let mut triples := []
    for ts in paths do
      let t := Compact.Context.shape ts
      unless decide (Compact.Context.Feasible n t) && t.lit == (Group.pool ts).length &&
          t.seq == Joined.count ts &&
          t.run == (ts.reverse.takeWhile Compact.Context.literal).length do
        throw <| IO.userError "shape"
      triples := t::triples
    let mut expected := []
    for l in [:n+1] do
      for c in [:n/3+1] do
        for p in [:n+1] do
          let t : Compact.Context.Totals := ⟨l,c,p⟩
          if Compact.Context.Feasible n t then expected := t::expected
    let unique := triples.eraseDups
    unless unique.length == expected.length && expected.all unique.contains do
      throw <| IO.userError "missing"
    IO.println s!"{n},{paths.length},{unique.length},{expected.length},{(n+1)^2*(n/3+1)}"
