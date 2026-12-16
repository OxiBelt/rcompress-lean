import RCompress.Formats.Zstd.Reverse.DeferredUnique

open RCompress LZ Zstd Backward Backward.Deferred

def main : IO Unit := do
  IO.println "case,alphabet,states,unique,reverse_equal"
  let lists : List (List Nat) := [[],[1],[3,1],[9,64,3],[7,2,11,1],[131071,5,1,2,3],[7,7,3]]
  for (ds,id) in lists.zipIdx do
    let xs := Catalog.all ds
    let ids := xs.foldl (fun (seen : Std.HashSet Nat) p => seen.insert (code 131071 p)) ∅
    let ys := Catalog.all ds.reverse
    let same := xs.length == ys.length && ys.all (fun p => ids.contains (code 131071 p))
    unless xs.length == Catalog.count ds.length &&
        (xs.length == ids.size) == (ds.eraseDups.length == ds.length) && same do
      throw <| IO.userError "uniqueness"
    IO.println s!"{id},{ds.length},{xs.length},{ids.size},{same}"
