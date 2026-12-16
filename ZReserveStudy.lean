import RCompress.Formats.Zstd.Joint.GroupSpace

open RCompress Zstd Zstd.Joined.Stored.Compact.Layout

def main : IO Unit := do
  IO.println "group,begin,limit,volume,phase,run,seq,lit"
  let mut next := 0
  for g in [:groups 128] do
    let b := bounds 128 g
    let last := placeRank 128 ⟨g,b.decode (b.volume-1)⟩
    let beg := placeRank 128 ⟨g,b.decode 0⟩
    unless beg == next && last+1 == start 128 (g+1) && last < 2^40 &&
        last+1 == beg+b.volume do throw <| IO.userError "range"
    IO.println s!"{g},{beg},{last+1},{b.volume},{b.phase},{b.run},{b.seq},{b.lit}"
    next := last+1
  unless next == total 128 do throw <| IO.userError "final"
