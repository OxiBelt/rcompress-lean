import RCompress.Formats.Deflate.Learned.LearnedTerminal

open RCompress LZ Deflate Deflate.Learned

def main : IO Unit := do
  let books := [trained [],trained [.copy 1 3],trained [.copy 2 5,.copy 1 8],
    trained [.lit 0,.copy 6 5],Learned.dense]
  let h : Bytes := List.replicate 12 0
  IO.println "case,book,cap,full_slots,slots,rows,affected,wraps"
  for (v,id) in [List.replicate 24 (0 : UInt8),
      (List.range 24).map (fun i => UInt8.ofNat (i%2)),h ++ [1] ++ h].zipIdx do
    for (b,k) in books.zipIdx do
      let rate := Quote.reader b .expanded
      for cap in [0,1,4,16] do
        let r : Learned.Request := ⟨h,v,1,6,4,cap⟩
        let support := Reach.mask b r.work.cap
        let slots := Reach.slots b r
        let mut q : Quote.Index := .init slots
        let mut full : Quote.Index := .init (Quote.horizon r)
        let mut changed := 0
        for j in [:v.length+1] do
          let i := h.length+v.length-j
          let out := Reach.next r rate support i q
          let baseline := Quote.row r rate i full
          unless out == baseline do throw <| IO.userError "shrink"
          if q.marks != full.marks then changed := changed+1
          for n in [1:slots+1] do
            unless q.rows.read [] n == full.rows.read [] n do throw <| IO.userError "age"
          q := q.push out
          full := full.push baseline
        IO.println s!"{id},{k},{cap},{Quote.horizon r},{slots},{v.length+1},{changed},{(v.length+1)/slots}"
