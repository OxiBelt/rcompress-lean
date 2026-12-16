import RCompress.Formats.Zstd.Reverse.AnchorEvidence

open RCompress LZ Zstd Backward Backward.Anchor

def main : IO Unit := do
  IO.println "n,parses,direct,extra,residual,floor_raised,floor_exact"
  for n in [7:12] do
    let mut total := 0
    let mut initialPass := 0
    let mut extra := 0
    let mut raised := 0
    let mut exactCount := 0
    for i in [:2^n] do
      let v := (List.range n).map fun j => UInt8.ofNat (i/2^j%2)
      for ts in LZ.enumerate Group.limits [] v do
        let req := asks 0 ts
        total := total+1
        if clean initial req then
          initialPass := initialPass+1
          exactCount := exactCount+1
          unless (probe initial ts).isSome do throw <| IO.userError "scan"
          continue
        let lo := floorPrice initial ts
        let old := Anchor.quote initial ts
        let choices := assignments initial req
        let fees := choices.map fun z => Floor.measure ts z.1
        unless old ≤ lo && fees.all (fun p => lo ≤ p) do throw <| IO.userError "price"
        if lo > old then raised := raised+1
        if fees.contains lo then exactCount := exactCount+1
        if let some z := probe initial ts then
          unless choices.contains z && (Search.serialize ts z.1).length == lo do
            throw <| IO.userError "witness"
          extra := extra+1
    IO.println s!"{n},{total},{initialPass},{extra},{total-initialPass-extra},{raised},{exactCount}"
