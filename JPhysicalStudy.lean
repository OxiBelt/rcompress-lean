import RCompress.Formats.Deflate.Learned.LearnedWitness

open RCompress LZ Wave Wave.Joint Deflate Deflate.Learned

def main : IO Unit := do
  IO.println "book,width,depth,n,parses,assignments,frontier,bits,issues"
  let sparseBook := trained [.lit 0,.copy 1 3]
  for (b,id) in [sparseBook,Learned.dense].zipIdx do
    for n in [:7] do
      for w in [1,2,4,8] do
        let r := JointFixed.Request.full [] (List.replicate n 0) 7 w 8
        let pts := product b r
        let front := Joint.Oracle.pareto pts
        let got := (Reach.schedule b .widths .binary r).map Solution.price
        unless front.length == got.length && front.all got.contains do throw <| IO.userError "pareto"
        for (bits,issues) in front do
          IO.println s!"{id},{w},{r.depth},{n},{(paths b r).length},{pts.length},{front.length},{bits},{issues}"
