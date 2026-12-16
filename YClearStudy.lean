import RCompress.Formats.Zstd.Reverse.AnchorTight

open RCompress Zstd Backward.Anchor

def main : IO Unit := do
  IO.println "literals,last,events,rejected,optimal_choices,same_price_other_value"
  for l in [0,1] do
    for last in [false,true] do
      let mut miss := 0
      let mut choices := 0
      let mut other := 0
      for a in [1:6] do
        for b in [1:6] do
          for c in [1:6] do
            let base : Repeats := ⟨a,b,c⟩
            for d in [1:7] do
              let q : Request := ⟨l,d⟩
              let v := least base q
              let best := (aliases base l d).filter (fun z => charge last z.1 == charge last v)
              unless (!best.isEmpty) == decide (Clear base q) &&
                  best.all (fun z => z.2 == Zstd.move base d) do throw <| IO.userError "move"
              if best.isEmpty then miss := miss+1
              choices := choices+best.length
              other := other+best.countP (fun z => z.1 != v)
      IO.println s!"{l},{last},750,{miss},{choices},{other}"
