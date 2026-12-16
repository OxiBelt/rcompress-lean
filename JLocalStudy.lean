import RCompress.Formats.Deflate.Learned.DistanceHistory
import RCompress.Formats.Deflate.Learned.LearnedLocal

open RCompress LZ Deflate Deflate.Learned

def main : IO Unit := do
  let books := [trained [],trained [.lit 0,.copy 1 3],trained [.lit 1,.copy 66 258],
    Learned.dense,Extreme.model]
  let examples := (List.range 256).map (fun n => Token.lit (UInt8.ofNat n)) ++
    (List.range' 1 32768).map (fun d => Token.copy d 3) ++
    ([1,5,8193,16385,32768].flatMap fun d => (List.range' 3 256).map (Token.copy d))
  IO.println "model,trials,enabled,disabled,maximum_charge"
  for (b,k) in books.zipIdx do
    let mut active := 0
    let mut high := 0
    for t in examples do
      let ok := b.enabled t
      unless ok == b.cheap t do throw <| IO.userError "charge"
      if ok then
        high := max high (Reprice.fees b.books 49 t)
        active := active+1
    IO.println s!"{k},{examples.length},{active},{examples.length-active},{high}"
