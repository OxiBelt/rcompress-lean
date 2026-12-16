import RCompress.Formats.Zstd.Reverse.ChoiceTradeoffs

open RCompress LZ Wave Zstd Backward Backward.Search Zstd.Joined

def main : IO Unit := do
  IO.println "a,b,w,budget,explicit,joint"
  for a in [4,5,6,7] do
    for b in [4,5,6,7] do
      let v : Bytes := List.replicate a 0 ++ List.replicate b 1
      for w in [2,3,4,8] do
        let r := Joined.Request.full v 17 w
        let old := (Stored.Wire.options Stored.Compact.boxes r).map (Stored.Wire.framed r)
        let joint := (Wire.options Search.baseline (Wire.fresh r)).map (Wire.framed r)
        let floor := (a+b+w-1)/w
        for budget in [floor:floor+4] do
          let best (xs : List (Nat × Nat)) :=
            ((xs.filter fun z => z.2 ≤ budget).map Prod.fst).min?.getD 0
          let p := best old
          let q := best joint
          unless p > 0 && q > 0 && q ≤ p do throw <| IO.userError "comparison"
          IO.println s!"{a},{b},{w},{budget},{p},{q}"
