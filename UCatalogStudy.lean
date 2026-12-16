import RCompress.Formats.Zstd.Reverse.DeferredCatalog

open RCompress LZ Zstd Backward Backward.Deferred

def main : IO Unit := do
  IO.println "cap,patterns,codepoints,valid,holes"
  for d in [:9] do
    let xs := Catalog.all (LZ.through d)
    let mut ids : Std.HashSet Nat := ∅
    for p in xs do
      unless decide p.Valid && decide (p.Fits d) do throw <| IO.userError "valid"
      ids := ids.insert (code d p)
    let mut valid := 0
    for i in [:space d] do
      let parsed := Deferred.read d (Wire.little 7 i)
      unless parsed.isSome == ids.contains i do throw <| IO.userError "coverage"
      if parsed.isSome then valid := valid+1
    IO.println s!"{d},{xs.length},{space d},{valid},{space d-valid}"
