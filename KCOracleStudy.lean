import RCompress.Formats.Deflate.Coupled.PairMinimum

open RCompress Deflate Deflate.Coupled

def main : IO Unit := do
  IO.println "literal,table,closed,oracle,body,bits,identical"
  for i in [:256] do
    let x := UInt8.ofNat i
    let b := Pairs.model x
    let opt := Describe.Number.Cache.Packed.bits b.books
    let n := b.bitCount [.lit x]
    unless b.fields.length == opt.length && opt.length+5 == n && n == Pairs.cost i do
      throw <| IO.userError "oracle"
    let table := match Pairs.mode i with
      | .pure => "pure"
      | .direct => "direct"
      | .same => "repeat"
      | .short => "short"
    IO.println s!"{i},{table},{b.fields.length},{opt.length},2,{n},{b.fields == opt}"
