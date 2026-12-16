import RCompress.Formats.Zstd.Reverse.DemandSynthesis

open RCompress LZ Zstd Backward

def main : IO Unit := do
  IO.println "distances,codes,old_tokens,new_tokens,old_bytes,new_bytes,largest_tokens,largest_bytes"
  for n in [1,2,3,4,5,8,12] do
    let ds := List.range' 1 n
    let keys := Alphabet.menu ds
    let mut old := 0
    let mut fresh := 0
    let mut before := 0
    let mut after := 0
    let mut t := 0
    let mut b := 0
    for (q,k) in keys do
      let naive := Construct.make 1 q k
      let xs := Short.build q k
      unless Backward.compile xs == some (q,k) &&
          Backward.Cost.copies xs == Backward.Cost.slots q &&
          xs.length == Backward.Cost.tokens q k &&
          Backward.Cost.span xs == Backward.Cost.bytes q k &&
          (Backward.alphabet xs).all ds.contains do throw <| IO.userError "generator"
      old := old+naive.length
      fresh := fresh+xs.length
      before := before+Backward.Cost.span naive
      after := after+Backward.Cost.span xs
      t := max t xs.length
      b := max b (Backward.Cost.span xs)
    IO.println s!"{n},{keys.length},{old},{fresh},{before},{after},{t},{b}"
