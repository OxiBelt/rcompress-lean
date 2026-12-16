import RCompress.Formats.Deflate.Learned.LearnedEarly

open RCompress LZ Wave Wave.Joint Deflate Deflate.Learned

def main : IO Unit := do
  let books := [trained [],trained [.lit 0],trained [.lit 0,.copy 1 3],
    trained [.lit 1,.lit 0,.copy 2 5],Learned.dense]
  IO.println "preset,book,sources,empty,prices,same_tokens"
  for h in [[],[0],[1,0,1,0]] do
    for (b,k) in books.zipIdx do
      let mut empty := 0
      let mut prices := 0
      let mut shared := 0
      for i in [:256] do
        let v := (List.range 8).map fun j => UInt8.ofNat (i/2^j%2)
        let r : Learned.Request := ⟨h,v,11,3,4,8⟩
        let first := baseline b r
        let last := early b r
        let xs := first.map Solution.price
        let ys := last.map Solution.price
        unless xs.length == ys.length && xs.all ys.contains && ys.all xs.contains &&
            last.all (fun x => x.run r.width r.work.cap h == some v) do
          throw <| IO.userError "guard"
        if ys.isEmpty then empty := empty+1
        shared := shared+last.countP fun x => first.any (fun y => x.price == y.price && x.tokens == y.tokens)
        prices := prices+ys.length
      IO.println s!"{h.length},{k},256,{empty},{prices},{shared}"
