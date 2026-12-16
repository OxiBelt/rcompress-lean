import RCompress.Formats.Zstd.Reverse.DeferredCatalog
import RCompress.Formats.Zstd.Reverse.PricePattern

open RCompress LZ Zstd Backward Backward.Deferred Deferred.Reduce

def main : IO Unit := do
  IO.println "d,canonical,ranges,collapsed,maximum_per_form"
  for d in [:9] do
    let all := Catalog.all (LZ.through d)
    let mut count := 0
    let mut distribution : Std.HashMap Nat Nat := ∅
    let mut peak := 0
    for s in all do
      let t := (reduce s).1
      let form := Reduce.project t
      unless form.restore == t do throw <| IO.userError "inverse"
      if decide (Canonical s) then count := count+1
      let id := code d form.restore
      let amount := distribution[id]?.getD 0 + 1
      distribution := distribution.insert id amount
      peak := max peak amount
    unless count == distribution.size do throw <| IO.userError "coverage"
    IO.println s!"{d},{count},{all.length},{all.length-count},{peak}"
