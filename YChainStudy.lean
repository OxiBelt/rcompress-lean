import RCompress.Formats.Zstd.Reverse.AnchorAdjacency

open RCompress LZ Zstd Zstd.Seq Backward Backward.Anchor

def main : IO Unit := do
  IO.println "n,sources,parses,normal,obstructed,assignments"
  for n in [:11] do
    let mut total := 0
    let mut neat := 0
    let mut values := 0
    for i in [:2^n] do
      let v := (List.range n).map fun j => UInt8.ofNat (i/2^j%2)
      for ts in LZ.enumerate Group.limits [] v do
        let qs := asks 0 ts
        let candidates := assignments initial qs
        let best := (candidates.map (fun p => offsetPrice p.1)).min?
        let price := offsetPrice (predict initial qs)
        unless normal ts == clean initial qs && normal ts == (best == some price) do
          throw <| IO.userError "adjacency"
        total := total+1
        values := values+candidates.length
        if normal ts then neat := neat+1
    IO.println s!"{n},{2^n},{total},{neat},{total-neat},{values}"
