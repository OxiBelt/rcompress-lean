import RCompress.Formats.Zstd.Reverse.FieldPotential

open RCompress LZ Zstd Backward

def main : IO Unit := do
  IO.println "first,tests,increase,unchanged,decrease,dead"
  let alphabet := Alphabet.menu [1,2,3,4]
  for v in [:5] do
    let mut steps := 0
    let mut up := 0
    let mut equal := 0
    let mut lower := 0
    let mut dead := 0
    for k in alphabet do
      for d in [1,2,3,4] do
        let old := some k
        let t := if v == 0 then Token.lit 0 else .copy d 3
        let tag := if v == 4 then d+3 else v
        let new := Backward.advance t tag old
        let x := Cost.load old
        let y := Cost.load new
        unless y ≤ x+Cost.request t && (v != 4 || y ≤ x) &&
            Cost.weight (expand old).fresh ≤ x do throw <| IO.userError "potential"
        steps := steps+1
        if new.isNone then dead := dead+1
        else if y > x then up := up+1
        else if y == x then equal := equal+1
        else lower := lower+1
    IO.println s!"{v},{steps},{up},{equal},{lower},{dead}"
