import RCompress.Formats.Deflate.Learned.DistanceHistory
import RCompress.Formats.Deflate.Learned.LearnedQuote

open RCompress LZ Deflate Deflate.Learned

def main : IO Unit := do
  IO.println "model,bits,max_literal,max_length,max_offset,trials,eligible,maximum"
  let books := [trained [],trained [.lit 0,.copy 1 3],trained [.lit 0,.copy 8193 257],
    Learned.dense,Extreme.model]
  let ts := (List.range 256).map (fun i => Token.lit (UInt8.ofNat i)) ++
    (List.range' 1 32768).map (fun d => Token.copy d (d%256+3)) ++
    [1,4,8192,24576,32768].flatMap (fun d => (List.range' 3 256).map (Token.copy d))
  for (b,k) in books.zipIdx do
    let a := Quote.make b
    let mut active := 0
    let mut high := 0
    let rate := Reprice.fees b.books 49
    for t in ts do
      let q := Quote.read a t
      unless q == (if b.enabled t then rate t else 0) do throw <| IO.userError "table"
      high := max high q
      if 0 < q then active := active+1
    let top (v : Array Nat) := v.foldl max 0
    IO.println s!"{k},{Quote.capacity a},{top a.literal},{top a.lengthFee},{top a.offset},{ts.length},{active},{high}"
