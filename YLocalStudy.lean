import RCompress.Formats.Zstd.Reverse.AnchorAlias

open RCompress Zstd Backward.Anchor

def main : IO Unit := do
  IO.println "literals,distance,anchors,one,two,three,raw,strict_vs_anchor"
  for l in [0,1,7] do
    for d in [1:8] do
      let mut amounts : Array Nat := #[0,0,0,0,0]
      let mut gains := 0
      for a in [1:7] do
        for b in [1:7] do
          for c in [1:7] do
            let base : Repeats := ⟨a,b,c⟩
            let edges := (envelope base).flatMap fun r => aliases r l d
            let fee := least base ⟨l,d⟩
            unless (edges.map Prod.fst).min? == some fee do throw <| IO.userError "anchor"
            let k := min 4 fee
            amounts := amounts.modify k (·+1)
            if fee < ((aliases base l d).map Prod.fst).min?.getD 0 then gains := gains+1
      IO.println s!"{l},{d},216,{amounts[1]?.getD 0},{amounts[2]?.getD 0},{amounts[3]?.getD 0},{amounts[4]?.getD 0},{gains}"
