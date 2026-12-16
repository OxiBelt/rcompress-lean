import RCompress.Formats.Deflate.Learned.LearnedCensus

open RCompress LZ Wave Wave.Joint Deflate Deflate.Learned

def main : IO Unit := do
  let h := List.replicate 12 (0 : UInt8)
  let data := [List.replicate 16 (0 : UInt8),[0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1],
    [0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0]]
  let books := [trained [],trained [.copy 1 3],trained [.copy 1 3,.copy 3 4,.copy 5 8],
    trained [.lit 0,.copy 1 3,.copy 2 6],Learned.dense]
  IO.println "case,book,groups,edges,empty_suffix,all_refused,overlap,proposals"
  for (v,id) in data.zipIdx do
    for (b,k) in books.zipIdx do
      let r : Learned.Request := ⟨h,v,9,6,4,16⟩
      let g := guardTariff b r
      let a := r.work.restricted
      let fetch := Joint.fetch a.input.size (Joint.build g a 4 16 v.length)
      let rate := Quote.reader b .paired
      let mut groups := 0
      let mut edges := 0
      let mut empty := 0
      let mut denied := 0
      let mut both := 0
      let mut proposals := 0
      for i in [h.length:a.input.size] do
        let es := a.edges i
        for j in [3:v.length+1] do
          let ts := es.filter (fun x => x.size == j)
          if ts.isEmpty then continue
          let n := ts.length
          let seen := Learned.Census.observe ts rate 16 i j fetch
          let control := ts.flatMap (Joint.proposals g 4 16 i fetch)
          for t in [Probe.Tree.inspect n, Probe.Tree.priceFirst n,
              Probe.Tree.scan (Probe.edges n).reverse, Probe.choose n 4 1] do
            unless Learned.Census.issue ts rate 4 16 i j fetch t == control do
              throw <| IO.userError "group"
          groups := groups+1
          edges := edges+n
          if !seen none then empty := empty+1
          if Probe.quiet seen then denied := denied+1
          if !seen none && Probe.quiet seen then both := both+1
          proposals := proposals+control.length
      IO.println s!"{id},{k},{groups},{edges},{empty},{denied},{both},{proposals}"
