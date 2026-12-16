import RCompress.Formats.Deflate.Learned.LearnedFeeIndex

open RCompress LZ Wave Wave.Joint Deflate Deflate.Learned

def main : IO Unit := do
  let h := List.replicate 96 (0 : UInt8)
  let v := List.replicate 9 (0 : UInt8)
  let books := [trained [],trained [.lit 0,.copy 1 3,.copy 5 6,.copy 78 3],Learned.dense]
  IO.println "book,depth,edges,classes,proposals,multiple_distances"
  for (b,id) in books.zipIdx do
    for depth in [0,1,4,16,64,96] do
      let r : Learned.Request := ⟨h,v,1,depth,4,96⟩
      let a := r.work.restricted
      let rate := Quote.reader b .expanded
      let fetch := fun _ => [Row.empty (b.tariff r)]
      let mut count := 0
      let mut shared := 0
      let mut outputs := 0
      let mut aliases := 0
      for i in [h.length:a.input.size] do
        let es := a.edges i
        for n in [3:v.length+1] do
          let ts := es.filter (fun t => t.size == n)
          let table := Learned.Census.table b ts
          let cached := Learned.Census.cached b ts
          let xs := ts.flatMap (Quote.offer cached 4 96 i fetch)
          let ys := ts.flatMap (Quote.offer rate 4 96 i fetch)
          unless xs == ys && table.size ≤ 30 && table.size ≤ ts.length do
            throw <| IO.userError "cache"
          count := count+ts.length
          shared := shared+table.size
          outputs := outputs+xs.length
          if xs.length > table.size then aliases := aliases+1
      IO.println s!"{id},{depth},{count},{shared},{outputs},{aliases}"
