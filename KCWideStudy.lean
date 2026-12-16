import RCompress.Formats.Deflate.Coupled.UniversalPairs

open RCompress Deflate Deflate.Dynamic Deflate.Coupled Deflate.Coupled.Pairs

def main : IO Unit := do
  IO.println "literal,edge,excess,slack,extra,gaps,commands,charge,header"
  for i in [:256] do
    let m := Pairs.metadata (mode i)
    let rs := Pairs.program i
    let u := UInt8.ofNat i
    let b := Pairs.model u
    unless Script.applyRuns m none rs == some (pairVector i 257 ++ [1]) &&
        inflate 1 (b.raw [.lit u]) == some [u] do throw <| IO.userError "pair"
    let c := match mode i with
      | .pure => "-"
      | .direct => "0"
      | .same => "16"
      | .short => "17"
    IO.println s!"{i},{edge i},{Pairs.excess i},{slack i},{c},{rs.length-3},{rs.length},{Script.price m rs},{b.fields.length}"
