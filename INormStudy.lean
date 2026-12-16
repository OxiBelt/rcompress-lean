import RCompress.Formats.Zstd.Reverse.DeferredCatalog
import RCompress.Formats.Zstd.Reverse.PriceNormal

open RCompress LZ Zstd Backward Backward.Deferred Deferred.Reduce

def main : IO Unit := do
  IO.println "alphabet,size,original,orientation_only,canonical,paid,highest,comparisons"
  for (ds,id) in [LZ.through 8,List.range' 61 8,[1,4,8,61,62,80,508,509],
      [1,60,61,62,63,507,508,509,510,131071]].zipIdx do
    let mut first : Std.HashSet Nat := ∅
    let mut outputs : Std.HashSet Nat := ∅
    let mut paid := 0
    let mut peak := 0
    let mut probes := 0
    let all := Catalog.all ds
    for s in all do
      let (out,n) := reduce s
      unless decide (Canonical out) && reduce out == (out,0) do
        throw <| IO.userError "state"
      first := first.insert (code 131071 (shorten s).1)
      outputs := outputs.insert (code 131071 out)
      if n > 0 then paid := paid+1
      peak := max peak n
      for r in [initial,⟨61,62,63⟩,⟨1,60,61⟩,⟨131071,508,509⟩] do
        for l in [0,1] do
          unless n+due out.book r l == due s.book r l do throw <| IO.userError "equivalence"
          probes := probes+1
    IO.println s!"{id},{ds.length},{all.length},{first.size},{outputs.size},{paid},{peak},{probes}"
