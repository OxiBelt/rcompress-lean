import RCompress.Formats.Deflate.Learned.LearnedExpiry

open RCompress LZ Deflate Deflate.Learned

def main : IO Unit := do
  let books := [trained [],trained [.copy 1 3],trained [.copy 2 5,.copy 1 8],
    trained [.lit 0,.copy 6 5],Learned.dense]
  let h : Bytes := List.replicate 12 0
  IO.println "case,book,cap,slots,rows,mask_skips,empty_rows,edges_avoided"
  for (v,id) in [List.replicate 24 (0 : UInt8),
      (List.range 24).map (fun i => UInt8.ofNat (i%2)),h ++ [1] ++ h].zipIdx do
    for (b,k) in books.zipIdx do
      let rate := Quote.reader b .expanded
      for cap in [0,1,4,16] do
        let r : Learned.Request := ⟨h,v,1,6,4,cap⟩
        let support := Reach.mask b r.work.cap
        let mut q := Quote.scan r rate 1
        let mut skip := 0
        let mut dead := 0
        let mut saved := 0
        for j in [:v.length] do
          let i := h.length+v.length-(j+1)
          let out := Reach.next r rate support i q
          unless out == Quote.row r rate i q do throw <| IO.userError "skip"
          if out.isEmpty then dead := dead+1
          if support &&& q.marks == 0 then
            skip := skip+1
            saved := saved+(r.work.restricted.edges i).length
          q := q.push out
        IO.println s!"{id},{k},{cap},{Reach.slots b r},{v.length},{skip},{dead},{saved}"
