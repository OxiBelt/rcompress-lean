import RCompress.Formats.Zstd.Reverse.SmallestGain

open RCompress LZ Zstd Backward Floor.Ten

def main : IO Unit := do
  IO.println "width,plain,tagged,old_prices,new_prices,at_floor_old_bytes,at_floor_joint_bytes"
  for w in [1:33] do
    let r := request w
    let chosen := Search.Wire.options Search.baseline (Search.Wire.fresh r)
    let first := Joined.Stored.Wire.options Joined.Stored.Compact.boxes r
    let prices := chosen.map (Search.Wire.framed r)
    let old := first.map (Joined.Stored.Wire.framed r)
    let expected := (18,issues w) :: if plain w < issues w then [(19,plain w)] else []
    unless prices.length == expected.length && prices.all expected.contains &&
        expected.all prices.contains && old == [(19,plain w)] do
      throw <| IO.userError "frontier"
    let quick := if issues w == plain w then 18 else 19
    IO.println s!"{w},{plain w},{issues w},{old.length},{prices.length},19,{quick}"
