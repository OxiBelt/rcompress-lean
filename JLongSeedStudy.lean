import RCompress.Formats.Deflate.Learned.LearnedRunHeader

open RCompress LZ Wave Wave.Joint Deflate Deflate.Learned

def main : IO Unit := do
  IO.println "fresh,header,source,window,width,copies,bits,bytes,issues"
  for f in [false,true] do
    let r := Learned.Run.query f
    let b := Learned.Run.book f
    unless b.fields == Training.header b.books do throw <| IO.userError "header"
    for k in [:8] do
      let ts := List.replicate (Learned.Run.lead f) (Token.lit 0) ++
        List.replicate k (Token.copy 1 10) ++ List.replicate (70-10*k) (Token.lit 0)
      let raw := b.raw ts
      let price := b.bitCount ts
      let issues := Direct.Period.cost r.width r.work.cap ts
      unless raw.length == 29 && price == 232-k &&
          readStream .complete 32768 r.history r.source.length raw == some (r.source,[]) do
        throw <| IO.userError "wire"
      IO.println s!"{f},{b.fields.length},{r.source.length},{r.work.cap},{r.width},{k},{price},{raw.length},{issues}"
