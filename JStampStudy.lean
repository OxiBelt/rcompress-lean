import RCompress.Formats.Deflate.Learned.LearnedRounding

open RCompress LZ Wave Wave.Joint Deflate Deflate.Learned Deflate.Learned.Round

def main : IO Unit := do
  let b := trained compressed
  unless b.books.literals == Round.ll && b.books.distances == [1] &&
      b.fields == Round.head && b.raw compressed == common++[24,3] &&
      b.raw plain == common++[88,53] do throw <| IO.userError "codebook"
  let got := Reach.schedule b .paired .binary request
  unless (got.map Solution.price).contains (122,2) &&
      (got.map Solution.price).contains (126,1) &&
      (project got).map bytePrice == [(16,1)] do throw <| IO.userError "ties"
  IO.println "extra_literals,lit_zero_count,copy_count,header_bits,copy_bits,literal_bits,same_bytes"
  for p in [:16] do
    for z in [1:6] do
      for f in [1:4] do
        let seed := List.replicate z (.lit 0 : Token) ++ List.replicate f (.copy 1 3 : Token) ++
          (List.range p).map (fun i => Token.lit (UInt8.ofNat (i+1)))
        let model := trained seed
        let tied := (model.raw compressed).length == (model.raw plain).length
        IO.println s!"{p},{z},{f},{model.fields.length},{model.bitCount compressed},{model.bitCount plain},{tied}"
