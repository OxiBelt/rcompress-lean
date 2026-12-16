import RCompress.Formats.Deflate.Learned.LearnedSeven

open RCompress LZ Wave Wave.Joint Deflate Deflate.Learned

def main : IO Unit := do
  IO.println "literal,header,copy_bits,literal_bits,byte_delta,gap,collapsed"
  for d in [1:20] do
    let seed := [Token.lit 0] ++ List.replicate 11 (.copy 1 3) ++
      [.lit (UInt8.ofNat d),.lit (UInt8.ofNat (d+1))]
    let b := trained seed
    let p := b.bitCount Seven.compressed
    let q := b.bitCount Seven.plain
    let gap := (q+7)/8-(p+7)/8
    let r := Seven.request
    let bit := oracle b r
    let bytes := byteOracle b r
    if d = 12 then
      unless b.fields == Seven.head && b.books.literals == Seven.ll &&
          b.books.distances == [1] && q-p == 7 && gap == 0 &&
          bit == [(152,1),(145,2)] && bytes == [(19,1)] do
        throw <| IO.userError "sharp"
    IO.println s!"{d},{b.fields.length},{p},{q},{gap},{q-p},{decide (bytes.length < bit.length)}"
