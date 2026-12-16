import RCompress.Formats.Deflate.Learned.DistanceHistory
import RCompress.Formats.Deflate.Learned.LearnedNibbles

open RCompress LZ Deflate Deflate.Learned

def main : IO Unit := do
  IO.println "model,bytes,fields,lookups,maximum"
  let books := [trained [],trained [.lit 0,.copy 1 3],trained [.lit 0,.copy 8193 257],
    Learned.dense,Extreme.model]
  let ts := (List.range 256).map (fun i => Token.lit (UInt8.ofNat i)) ++
    (List.range' 1 32768).map (fun d => Token.copy d ((d-1)%256+3)) ++
    [1,4,8192,24576,32768].flatMap (fun d => (List.range' 3 256).map (Token.copy d))
  for (b,k) in books.zipIdx do
    let a := Quote.make b
    let p := Quote.nibbles b
    let mut high := 0
    unless p.size == 158 do throw <| IO.userError "alignment"
    for (x,i) in (Quote.widths b).zipIdx do
      unless Quote.nibble p i == x do throw <| IO.userError "width"
    for t in ts do
      let q := Quote.price p t
      unless q == Quote.read a t do throw <| IO.userError "packed"
      high := max high q
    IO.println s!"{k},{p.size},{(Quote.widths b).length},{ts.length},{high}"
