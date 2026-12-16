import RCompress.Formats.Deflate.Learned.LearnedBytes

open RCompress LZ Wave Wave.Joint Deflate Deflate.Learned

def main : IO Unit := do
  IO.println "book,width,n,parses,schedules,bit_points,byte_points,min_bytes"
  let books := [trained [.lit 0,.copy 1 3],trained [.lit 0,.lit 1,.copy 1 3,.copy 1 4],
    Learned.dense]
  for (b,k) in books.zipIdx do
    for w in [1,2,4,8] do
      for n in [:7] do
        let v := List.replicate n (0 : UInt8)
        let r := JointFixed.Request.full [] v 3 w 8
        let ps := product b r
        let expected := Joint.Oracle.pareto (ps.map roundPrice)
        let got := Reach.schedule b .widths .binary r
        let wire := project got
        let prices := wire.map bytePrice
        unless prices.length == expected.length && expected.all prices.contains &&
            wire.all (fun x => (b.raw x.tokens).length == (bytePrice x).1) do
          throw <| IO.userError "bytes"
        let best := (prices.map Prod.fst).min?.getD 0
        IO.println s!"{k},{w},{n},{(paths b r).length},{ps.length},{got.length},{wire.length},{best}"
