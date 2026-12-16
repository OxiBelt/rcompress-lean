import RCompress.Formats.Zstd.Templates.ReuseFirst

open RCompress Zstd Huffman Templates
def main : IO Unit := do
  IO.println "current,bytes,hit,miss,reuse_cost,saved_by_reuse"
  for a in List.finRange 241 do
    let prior := some (Pairs.book a)
    let xs := (List.range 32).map (fun i => Pairs.restore a (i%16))
    let outside := UInt8.ofNat ((a.val+17)%256)
    let r := (Plan.mk a false).price xs.length
    let f := (Plan.mk a true).price xs.length
    unless previous prior xs == some a && (previous none xs).isNone &&
        (previous prior (outside::xs)).isNone && 5 ≤ f-r && f-r ≤ 14 do
      throw <| IO.userError "reuse"
    IO.println s!"{a.val},{xs.length},true,true,{r},{f-r}"
