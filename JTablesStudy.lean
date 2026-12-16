import RCompress.Formats.Deflate.Learned.LearnedLayouts

open RCompress LZ Deflate Deflate.Learned

def main : IO Unit := do
  let data : List Bytes := [[],[0,1,2,3],[0,0,0,0],[0,1,0,1,0,1,0,1,0,1,0,1],
    List.replicate 18 0,List.range 32 |>.map UInt8.ofNat]
  IO.println "case,depth,layout,literals,copies,bytes,byte_probes,band_calls,extra_charges,frontier"
  for (v,id) in data.zipIdx do
    for depth in [0,2,18] do
      let r : Learned.Request := ⟨[],v,17,depth,4,32⟩
      let ts := (List.range v.length).flatMap r.work.restricted.edges
      let l := ts.countP fun t => match t with | .lit _ => true | _ => false
      let c := ts.length-l
      let b := trained [.lit 0,.lit 1,.copy 1 3,.copy 2 4,.copy 4 7]
      let expected := ts.map (Quote.read (Quote.make b))
      let mut count := 0
      for (k,i) in Quote.menu.zipIdx do
        let measured := Quote.bill l c k
        let keep := Quote.efficient l c k
        if keep then count := count+1
        unless expected == ts.map (Quote.reader b k) do throw <| IO.userError "packed"
        IO.println s!"{id},{depth},{i},{l},{c},{measured.bytes},{measured.reads},{measured.bands},{measured.extras},{keep}"
      unless count == (if c = 0 then 1 else 3) do throw <| IO.userError "frontier"
