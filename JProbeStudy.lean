import RCompress.Formats.Deflate.Learned.LearnedProbes

open RCompress LZ Wave Wave.Joint Deflate Deflate.Learned

def main : IO Unit := do
  let books := [trained [],trained [.lit 0,.lit 1],trained [.lit 0,.lit 1,.copy 1 3,.copy 2 4],
    trained [.lit 0,.copy 1 9,.copy 3 10],Learned.dense]
  let history := [0,1,0,1,0,0,0,0]
  let data : List Bytes := [List.replicate 16 0,
    (List.range 16).map (fun i => UInt8.ofNat (i%2)),[0,0,0,1,0,1,0,1,0,0,1,1,0,0,0,1],
    [1,2,1,2,1,0,0,0,1,1,0,1,0,1,1,2]]
  IO.println "input,book,depth,edges,price_first,prices_with_hint,pointers_price_first,pointers_with_hint,offers"
  for (v,id) in data.zipIdx do
    for (b,k) in books.zipIdx do
      let rate := Quote.reader b .widths
      for d in [0,2,5,16] do
        let r : Learned.Request := ⟨history,v,19,d,4,16⟩
        let a := r.work.restricted
        let n := a.input.size
        let g := guardTariff b r
        let look := Joint.fetch n (Joint.build g a 4 16 v.length)
        let mut edges := 0
        let mut early := 0
        let mut new := 0
        let mut oldRead := 0
        let mut newRead := 0
        let mut total := 0
        for i in [history.length:n] do
          let ts := a.edges i
          let ys := admitted a 16 i
          let xs := ys.filter b.enabled
          let costs := Quote.tested 16 i look ts
          let pointers := Quote.loaded rate 16 i look ts
          let hint (j : Nat) := !(look (i+j)).isEmpty
          let got := ts.flatMap (Quote.hinted hint rate 4 16 i look)
          unless costs ≤ ys.length && costs ≤ Gate.visits 16 i look ts &&
              pointers ≤ costs && pointers ≤ xs.length && got == Joint.expand g a 4 16 i look do
            throw <| IO.userError "presence"
          edges := edges+ts.length
          early := early+ys.length
          new := new+costs
          oldRead := oldRead+xs.length
          newRead := newRead+pointers
          total := total+got.length
        IO.println s!"{id},{k},{d},{edges},{early},{new},{oldRead},{newRead},{total}"
