import RCompress.Formats.Deflate.Learned.LearnedBandPolicy

open RCompress LZ Wave Wave.Joint Deflate Deflate.Learned

def main : IO Unit := do
  let h := List.replicate 96 (0 : UInt8)
  let v := List.replicate 9 (0 : UInt8)
  let books := [trained [],trained [.lit 0,.copy 1 3,.copy 5 6,.copy 78 3],Learned.dense]
  IO.println "book,depth,enabled_suffix,edges,classes,proposals,scan_probes"
  for (b,id) in books.zipIdx do
    for depth in [0,1,4,16,64,96] do
      for live in [false,true] do
        let r : Learned.Request := ⟨h,v,1,depth,4,96⟩
        let a := r.work.restricted
        let rate := Quote.reader b .expanded
        let fetch := fun _ => if live then [Row.empty (b.tariff r)] else []
        let mut count := 0
        let mut shared := 0
        let mut outputs := 0
        let mut aliases := 0
        for i in [h.length:a.input.size] do
          let es := a.edges i
          for n in [3:v.length+1] do
            let ts := es.filter (fun t => t.size == n)
            let table := Learned.Census.table b ts
            let t := Probe.Tree.scan (Probe.edges (Learned.Census.groups ts).length)
            let xs := Learned.Census.expand b ts 4 96 i n fetch t
            let ys := ts.flatMap (Quote.offer rate 4 96 i fetch)
            unless xs == ys && table.size ≤ 30 && table.size ≤ ts.length do
              throw <| IO.userError "cache"
            count := count+ts.length
            shared := shared+table.size
            outputs := outputs+xs.length
            aliases := aliases + (t.path (Learned.Census.code b ts live)).length
        IO.println s!"{id},{depth},{live},{count},{shared},{outputs},{aliases}"
