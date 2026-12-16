import RCompress.Formats.Zstd.Joint.FrameRegret

open RCompress LZ Wave Zstd Zstd.Joined Stored

def main : IO Unit := do
  IO.println "length,width,sources,frame_prices,frontiers_with_tradeoffs"
  for n in List.range 9 ++ [12,13,15,16,24,31,32,33,34,35,36,37,38] do
    let samples := if n ≤ 8 then 2^n else if n ≤ 16 then 4 else 3
    for w in [4,8] do
      let mut seen := 0
      let mut multiple := 0
      for j in [:samples] do
        let v := if n ≤ 8 then (List.range n).map (fun i => UInt8.ofNat (j/2^i%2))
          else if j == 0 then Experiments.HeaderThreshold.source.take n
          else (List.range n).map (fun i => UInt8.ofNat (i%(if j == 3 then 4 else j*7+1)))
        let r := Joined.Request.full v 23 w
        let high := Gap.whole r r.solve
        let actual := (Wire.options Compact.boxes r).map (Wire.framed r)
        unless high.length == actual.length && actual.all high.contains do
          throw <| IO.userError "frontier"
        seen := seen + actual.length
        if actual.length > 1 then multiple := multiple+1
      IO.println s!"{n},{w},{samples},{seen},{multiple}"
