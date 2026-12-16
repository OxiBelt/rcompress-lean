import RCompress.Formats.Deflate.Learned.LearnedBound

open RCompress LZ Deflate Deflate.Learned

def main : IO Unit := do
  IO.println "size,book,tail,slots,initial,actual,prices"
  let models := [trained [],trained [.lit 0],trained [.lit 0,.copy 1 3],
    trained [.lit 0,.copy 3 16],Learned.dense]
  for (b,k) in models.zipIdx do
    for n in [0,1,7,32,257,259,775] do
      for tail in [0,3,n] do
        let v := List.replicate (n-tail) 1 ++ List.replicate (min tail n) 0
        let r : Learned.Request := ⟨[0,0,1],v,3,0,4,16⟩
        let p := Reach.plan b .widths r
        let result := p.run
        let initial := Quote.check b .widths r
        unless result.1 == initial.1 && result.2 ≤ initial.2 && initial.2 ≤ n do
          throw <| IO.userError "cutoff"
        IO.println s!"{n},{k},{tail},{p.window},{initial.2},{result.2},{result.1.length}"
