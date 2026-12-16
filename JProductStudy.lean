import RCompress.Formats.Deflate.Learned.LearnedProduct

open RCompress LZ Wave Wave.Joint Deflate Deflate.Learned

def encodable (b : Model) (ts : List Token) :=
  (Training.left ts).all (fun i => 0 < PrefixCode.width b.books.literals i) &&
    (Training.right ts).all (fun i => 0 < Learned.width b.books i)

def main : IO Unit := do
  let books := [trained [],trained [.lit 0,.lit 1,.copy 1 3,.copy 2 4],
    trained [.copy 1 3,.copy 2 4],Learned.dense]
  IO.println "book,width,inputs,parses,supported,product,points,empty"
  for (b,id) in books.zipIdx do
    for w in [1,2,4] do
      let mut total := 0
      let mut live := 0
      let mut assignments := 0
      let mut points := 0
      let mut empty := 0
      let h : Bytes := [0,1,0]
      for i in [:32] do
        let v := (List.range 5).map (fun j => UInt8.ofNat (i/2^j%2))
        let r := JointFixed.Request.full h v 3 w 5
        let ts := LZ.enumerate Deflate.limits h v
        let paths := ts.filter (encodable b)
        let product := paths.flatMap fun path =>
          let cost := (b.encode true path).length
          (Rebase.routes r.work.cap path [Direct.mode w]).map (fun us => (cost,us.length))
        let expected := Joint.Oracle.pareto product
        let got := (Reach.schedule b .expanded .binary r).map Solution.price
        unless expected.all got.contains && expected.length == got.length do
          throw <| IO.userError "physical"
        total := total+ts.length
        live := live+paths.length
        assignments := assignments+product.length
        points := points+got.length
        if got.isEmpty then empty := empty+1
      IO.println s!"{id},{w},32,{total},{live},{assignments},{points},{empty}"
