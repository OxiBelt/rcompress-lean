import RCompress.Formats.Deflate.Learned.DistanceHistory
import RCompress.Formats.Deflate.Learned.LearnedPacked

open RCompress LZ Deflate Deflate.Learned

def main : IO Unit := do
  IO.println "model,literal_bytes,length_bytes,offset_bytes,lookups,maximum"
  let books := [trained [],trained [.lit 0,.copy 1 3],trained [.lit 0,.copy 8193 257],
    Learned.dense,Extreme.model]
  let ts := (List.range 256).map (fun i => Token.lit (UInt8.ofNat i)) ++
    (List.range' 1 32768).map (fun d => Token.copy d ((d-1)%256+3)) ++
    [1,4,8192,24576,32768].flatMap (fun d => (List.range' 3 256).map (Token.copy d))
  for (b,k) in books.zipIdx do
    let a := Quote.make b
    let p := Quote.compress a
    let mut high := 0
    unless p.bytes == 307 do throw <| IO.userError "alignment"
    for t in ts do
      let q := p.lookup t
      unless q == Quote.read a t do throw <| IO.userError "packed"
      high := max high q
    IO.println s!"{k},{p.literal.size},{p.lengthFee.size},{p.offset.size},{ts.length},{high}"
