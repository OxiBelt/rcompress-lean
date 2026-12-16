import RCompress.Formats.Deflate.Learned.DistanceHistory
import RCompress.Formats.Deflate.Learned.LearnedFused

open RCompress LZ Wave Wave.Joint Deflate Deflate.Learned

def main : IO Unit := do
  let h : Bytes := [0,1,0,1,0,1,0,0]
  let v := h ++ h
  IO.println "model,layout,positions,edges,eligible,proposals,maximum"
  let books := [trained [],trained [.lit 0,.lit 1,.copy 1 3,.copy 2 4],
    trained [.lit 1,.copy 6 6],Learned.dense,Extreme.model]
  for (b,k) in books.zipIdx do
    let r : Learned.Request := ⟨h,v,7,16,4,16⟩
    let a := r.work.restricted
    let g := guardTariff b r
    let fetch := Joint.fetch a.input.size (Joint.build g a 4 16 v.length)
    for (s,id) in Quote.menu.zipIdx do
      let rate := Quote.reader b s
      let mut edges := 0
      let mut active := 0
      let mut high := 0
      let mut count := 0
      for i in [h.length:a.input.size] do
        for t in a.edges i do
          let x := rate t
          let out := Quote.offer rate 4 16 i fetch t
          unless x == (if b.enabled t then b.rate r t else 0) && x ≤ 48 &&
              (decide (0 < x) == b.enabled t) && out == proposals g 4 16 i fetch t do
            throw <| IO.userError "quote"
          edges := edges+1
          active := active+if x > 0 then 1 else 0
          count := count+out.length
          high := max high x
      IO.println s!"{k},{id},{v.length},{edges},{active},{count},{high}"
