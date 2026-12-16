import RCompress.Formats.Zstd.Reverse.DeferredCatalog
import RCompress.Formats.Zstd.Reverse.PriceQuotient

open RCompress LZ Zstd Backward Backward.Deferred Deferred.Reduce

def main : IO Unit := do
  IO.println "cap,patterns,remaining,changed,settled,comparisons"
  for cap in [:8] do
    let all := Catalog.all (LZ.through cap)
    let mut ids : Std.HashSet Nat := ∅
    let mut changed := 0
    let mut settled := 0
    let mut paid := 0
    for s in all do
      let (q,n) := shorten s
      unless decide (Simple q) && decide q.Valid do throw <| IO.userError "reduced"
      ids := ids.insert (code cap q)
      if s != q then changed := changed+1
      if n > 0 then settled := settled+1
      for r in [initial,⟨5,2,1⟩,⟨1,1,1⟩,⟨6,5,4⟩,⟨8,4,8⟩] do
        for l in [0,1] do
          unless due s.book r l == n+due q.book r l do throw <| IO.userError "settlement"
          paid := paid+1
    IO.println s!"{cap},{all.length},{ids.size},{changed},{settled},{paid}"
