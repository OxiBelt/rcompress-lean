import RCompress.Formats.Deflate.Learned.DistanceCharge
import RCompress.Formats.Deflate.Learned.LearnedTariff

open RCompress LZ Deflate Deflate.Learned

def sees (b : Model) (ts : List Token) :=
  (Training.left ts).all (fun i => 0 < PrefixCode.width b.books.literals i) &&
    (Training.right ts).all (fun i => 0 < Learned.width b.books i)

def main : IO Unit := do
  let data : List Bytes := [[],[0,0,0,0],[1,1,1,1],[0,1,0,1,0,1,0,1],
    List.replicate 9 0,[0,1,2,3,4,5,6,7,8,9]]
  let models := [trained [],trained [.lit 0],trained [.lit 0,.copy 1 3],
    trained [.lit 0,.lit 1,.copy 2 6],Learned.dense]
  IO.println "input,model,n,fixed,limit,parses,supported,rejected"
  for (v,i) in data.zipIdx do
    let r : Learned.Request := ⟨[],v,7,32,4,32⟩
    let ps := LZ.enumerate Deflate.limits [] v
    for (b,j) in models.zipIdx do
      let mut good := 0
      for ts in ps do
        let fee := b.estimate r ts
        let ok := sees b ts
        unless ok == decide (fee < b.ceiling r) &&
            (!ok || (fee == b.bitCount ts && (b.raw ts).length == (fee+7)/8)) do
          throw <| IO.userError "sentinel"
        if ok then good := good+1
      IO.println s!"{i},{j},{v.length},{b.fixed},{b.ceiling r},{ps.length},{good},{ps.length-good}"
