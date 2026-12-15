import RCompress.Formats.Container.PlacementPrices

open RCompress RCompress.Container Placement Trade Builder

def main : IO Unit := do
  IO.println "name,positions,accepted,profile_comparisons,strict_reductions,earlier_ties"
  for (name,vs) in Batch.Gaps.groups do
    let b := basis vs
    let rows := ((Trade.scan (rows vs)).reverse).zip (Batch.spans vs)
    let mut accepted := 0
    let mut tests := 0
    let mut wins := 0
    let mut ties := 0
    let mut last : Option Trade.Cost := none
    for ((v,x),i) in rows.zipIdx do
      let s := Batch.gap vs i
      let cand := evaluate b v i x
      for flag in [Convention.main,.ordering] do
        for pad in [false,true] do
          let p : Profile := ⟨flag,pad⟩
          unless cand == observe p s && cand.isSome == (s.emit p).isSome do
            throw <| IO.userError s!"cost {name}/{i}"
          tests := tests+1
      if let some a := cand then
        accepted := accepted+1
        if let some z := last then
          if a.cost.bytes < z.bytes then wins := wins+1
          if a.cost.available == z.available then ties := ties+1
        last := some a.cost
    IO.println s!"{name},{rows.length},{accepted},{tests},{wins},{ties}"
