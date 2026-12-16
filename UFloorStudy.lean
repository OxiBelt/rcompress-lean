import RCompress.Formats.Zstd.Reverse.DeferredMinimum

open RCompress LZ Zstd Backward Backward.Deferred

def main : IO Unit := do
  IO.println "first,second,third,orientation,code,truncated,fee,optimal_width"
  for (a,b,c) in [(5,6,4),(6,5,4),(8,9,7),(12,19,15),(131051,131052,131053)] do
    let mk (f : Bool) := Pattern.three a b c false false false true f
    let one := mk true
    let two := mk false
    unless Catalog.encode 55 one.book == Catalog.encode 55 two.book &&
        Catalog.encode 56 one.book != Catalog.encode 56 two.book do
      throw <| IO.userError "truncation"
    for f in [false,true] do
      let xs := (mk f).book
      let full := Catalog.encode 56 xs
      let trunc := Catalog.encode 55 xs
      unless Catalog.decode full == xs do throw <| IO.userError "recovery"
      let fee := due xs initial 0
      IO.println s!"{a},{b},{c},{f},{Wire.value full},{Wire.value trunc},{fee},56"
