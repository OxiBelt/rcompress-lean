import RCompress.Formats.Deflate.Learned.DistanceHistory
import RCompress.Formats.Deflate.Learned.LearnedRing

open RCompress LZ Wave Wave.Joint Deflate Deflate.Learned
def main : IO Unit := do
  let books := [trained [],trained [.lit 0,.lit 1,.copy 1 3,.copy 4 5],
    trained [.lit 1,.lit 2,.copy 2 3,.copy 3 6],Learned.dense,Extreme.model]
  IO.println "history,book,queries,ordered_checks,nonempty,prices,bytes"
  for h in [[],[0,1],[0,0,1,0,0,0,0,1]] do
    for (b,k) in books.zipIdx do
      let mut queries := 0
      let mut cases := 0
      let mut live := 0
      let mut rows := 0
      let mut packed := 0
      let rates := Quote.menu.map (Quote.reader b)
      for j in [:65] do
        let v := (List.range (j%13)).map fun i => UInt8.ofNat (j/2^(i%6)%2)
        let r : Learned.Request := ⟨h,v,1+j%13,j%12,1+j%7,j%9⟩
        let control := baseline b r
        queries := queries+1
        for rate in rates do
          unless Quote.solver r rate b.fixed == control do throw <| IO.userError "witness"
          cases := cases+1
        if !control.isEmpty then live := live+1
        rows := rows+control.length
        for x in control do
          let raw := b.raw x.tokens
          unless readStream .complete 32768 h v.length raw == some (v,[]) &&
              raw.length == (x.price.1+7)/8 do throw <| IO.userError "raw"
          packed := packed+raw.length
      IO.println s!"{h.length},{k},{queries},{cases},{live},{rows},{packed}"
