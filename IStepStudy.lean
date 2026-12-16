import RCompress.Formats.Zstd.Reverse.DeferredCatalog
import RCompress.Formats.Zstd.Reverse.PriceSimulation

open RCompress LZ Zstd Backward Backward.Deferred Deferred.Reduce

def main : IO Unit := do
  IO.println "alphabet,patterns,steps,reduced,early,checks"
  for (ds,id) in [LZ.through 5,[1,5,6,61,63],[60,61,62,63,64]].zipIdx do
    let all := Catalog.all ds
    let tokens := Token.lit 0 :: (ds ++ [131071]).map (fun d => Token.copy d 3)
    let mut reducedCount := 0
    let mut early := 0
    let mut checks := 0
    for p in all do
      for t in tokens do
        let old := Deferred.next t p.book
        let (s,fee) := Reduce.apply t p
        unless decide (Canonical s) && decide s.Valid &&
            s.book.isEmpty == old.1.isEmpty do throw <| IO.userError "shape"
        if s.book != old.1 then reducedCount := reducedCount+1
        if fee > old.2 then early := early+1
        for r in [initial,⟨61,62,63⟩,⟨5,5,1⟩] do
          for l in [0,1] do
            unless fee+due s.book r l == old.2+due old.1 r l do throw <| IO.userError "cost"
            checks := checks+1
    IO.println s!"{id},{all.length},{all.length*tokens.length},{reducedCount},{early},{checks}"
