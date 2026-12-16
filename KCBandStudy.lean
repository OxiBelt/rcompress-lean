import RCompress.Formats.Deflate.Coupled.SparseCatalogue

open RCompress Deflate Deflate.Dynamic Deflate.Coupled.Band

def main : IO Unit := do
  IO.println "slot,start,end,positions,script,header,body,total"
  for i in List.finRange 5 do
    let b := model i
    let mut count := 0
    for n in [:256] do
      let on := PrefixCode.width b.books.literals n > 0
      unless decide on == decide (start i ≤ n ∧ n < start i+15) do
        throw <| IO.userError "support"
      if decide on then
        let x := UInt8.ofNat n
        let ts := [LZ.Token.lit x]
        unless b.bitCount ts == 96 && inflate 1 (b.raw ts) == some [x] do
          throw <| IO.userError "dynamic"
        count := count+1
    IO.println s!"{i.val},{start i},{start i+14},{count},{Script.price table (program i)},{b.fields.length},8,96"
