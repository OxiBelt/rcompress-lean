import RCompress.Formats.Zstd.Reverse.OffsetTradeWitness

open RCompress LZ Zstd Backward Post Post.Gap

def main : IO Unit := do
  let kept := keep r
  let q := Search.Wire.fresh r
  let prices := (Search.Wire.options Search.baseline q).map (Search.Wire.framed r)
  unless prices.contains (22,4) && (frontierAfter r).all (fun p => 14 ≤ p.1) do
    throw <| IO.userError "separation"
  IO.println "path,match_count,retained,explicit,issues,assignments,joint,minima"
  for (ts,i) in (paths r).zipIdx do
    let all := (assignments initial (asks 0 ts)).map fun (vs,_) =>
      (Search.serialize ts vs).length
    let best := all.min?.getD 0
    let (amount,issues) := fee r ts
    let selected := kept.contains ts
    unless Gap.test ts && (best > 13 || !selected) && amount == (Joined.Stored.body ts).length do
      throw <| IO.userError "coverage"
    IO.println s!"{i},{Joined.count ts},{selected},{amount},{issues},{all.length},{best},{all.count best}"
