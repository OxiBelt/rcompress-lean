import RCompress.Formats.Deflate.Learned.LearnedSupport

open RCompress LZ Deflate Deflate.Learned

def sees (b : Model) (ts : List Token) :=
  (Training.left ts).all (fun i => 0 < PrefixCode.width b.books.literals i) &&
    (Training.right ts).all (fun i => 0 < Learned.width b.books i)

def main : IO Unit := do
  let models := [trained [],trained [.lit 0],trained [.lit 0,.copy 1 3],
    trained [.lit 0,.lit 1,.copy 2 3],Learned.dense]
  IO.println "seed,width,queries,preliminary,disabled,empty,efficient"
  for (b,id) in models.zipIdx do
    for w in [2,4,8] do
      let mut total := 0
      let mut retained := 0
      let mut empty := 0
      for i in [:256] do
        let v := (List.range 8).map fun j => UInt8.ofNat (i/2^j%2)
        let r : Learned.Request := ⟨[],v,7,8,w,8⟩
        let rows := r.work.solve (b.tariff r)
        let ok := supported b r rows
        let all := (LZ.enumerate Deflate.limits [] v).filter (sees b)
        let prices := all.map fun ts => (b.bitCount ts,Wave.Direct.Period.cost w r.work.cap ts)
        let best := Wave.Joint.Oracle.pareto prices
        let chosen := ok.map (·.price)
        unless best.length == chosen.length && best.all chosen.contains && chosen.all best.contains do
          throw <| IO.userError "coverage"
        total := total+rows.length
        retained := retained+ok.length
        if ok.isEmpty then empty := empty+1
      IO.println s!"{id},{w},256,{total},{total-retained},{empty},{retained}"
