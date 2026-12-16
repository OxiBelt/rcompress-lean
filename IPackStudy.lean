import RCompress.Formats.Zstd.Reverse.DeferredCatalog
import RCompress.Formats.Zstd.Reverse.PricePacked

open RCompress LZ Zstd Backward Backward.Deferred

def main : IO Unit := do
  IO.println "cap,states,residuals,address_bits,maximum,checked_prices"
  for d in [0,1,2,4,8,255,508,131071] do
    let ds := (LZ.through d).take 5 ++ (List.range' (d-2) 3).filter (fun z => z > 5)
    let all := Catalog.all ds
    let mut codes : Std.HashSet Nat := ∅
    let mut high := 0
    let mut checked := 0
    for s in all do
      let (i,paid) := Reduce.record d s
      let prev := Reduce.read d i
      unless prev == (Reduce.reduce s).1 && i < 2^54 do throw <| IO.userError "record"
      codes := codes.insert i
      high := max high i
      for r in [initial,⟨d,d-1,d-2⟩,⟨61,62,63⟩] do
        for l in [0,1] do
          unless paid+due prev.book r l == due s.book r l do throw <| IO.userError "observe"
          checked := checked+1
    IO.println s!"{d},{all.length},{codes.size},{(Reduce.space d - 1).log2+1},{high},{checked}"
