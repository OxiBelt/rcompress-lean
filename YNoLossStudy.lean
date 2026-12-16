import RCompress.Formats.Zstd.Reverse.EarlyParity

open RCompress LZ Wave Zstd Backward Zstd.Joined

def main : IO Unit := do
  IO.println "n,width,sources,efficient,compressed,bytes,issues"
  for n in [:10] do
    for w in [3,8] do
      let mut rows := 0
      let mut coded := 0
      let mut bytes := 0
      let mut issues := 0
      for i in [:2^n] do
        let v := (List.range n).map (fun j => UInt8.ofNat (i/2^j%2))
        let r := Joined.Request.full v 13 w
        let plans := Search.Wire.options Search.baseline (Search.Wire.fresh r)
        let xs := plans.map (Search.Wire.framed r)
        let ys := (Stored.Wire.options Stored.Compact.boxes r).map (Stored.Wire.framed r)
        unless !xs.isEmpty && xs.length == ys.length && xs.all ys.contains do
          throw <| IO.userError "parity"
        rows := rows + xs.length
        coded := coded+plans.countP fun a => (Search.Wire.block r a).kind == 2
        bytes := bytes + (xs.map Prod.fst).sum
        issues := issues + (xs.map Prod.snd).sum
      IO.println s!"{n},{w},{2^n},{rows},{coded},{bytes},{issues}"
