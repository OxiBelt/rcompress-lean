import RCompress.Formats.Deflate.Learned.DistanceHistory
import RCompress.Formats.Deflate.Learned.LearnedSweep

open RCompress LZ Wave Wave.Joint Wave.Local.Skip Deflate Deflate.Learned

def main : IO Unit := do
  let h : Bytes := [0,1,0,1,0,0,0,0]
  let books := [trained [],trained [.copy 1 3],trained [.copy 2 4,.copy 1 7],trained [.lit 0,.copy 1 3],
    trained [.lit 0,.lit 1,.copy 2 4,.copy 4 8],Learned.dense,Extreme.model]
  IO.println "workload,book,inputs,checks,solutions,exact_rows,exact_blanks,wire_bytes"
  for w in [:3] do
    for (b,k) in books.zipIdx do
      let mut checks := 0
      let mut total := 0
      let mut raw := 0
      let mut rows := 0
      let mut skipped := 0
      for j in [:12] do
        let v := (List.range j).map fun i =>
          if w = 0 then 0 else UInt8.ofNat (if w = 1 then i%2 else (119*j+53)/2^(i%8)%2)
        let r : Learned.Request := ⟨h,v,7,4,1+j%6,16⟩
        let xs := baseline b r
        for u in Quote.menu do
          let p := Reach.plan b u r
          for m in options do
            let z := p.report (quick (search p.support 9 m))
            let ys := Joint.finish (Flat.tariff p.rate p.fixed) z.root
            unless ys == xs && z.rows+z.blanks == j+1 do throw <| IO.userError "schedule"
            if m == .binary && u == .widths then
              rows := rows+z.rows
              skipped := skipped+z.blanks
            checks := checks+1
        total := total+xs.length
        for x in xs do
          let block := b.raw x.tokens
          unless readStream .complete 32768 h j block == some (v,[]) do
            throw <| IO.userError "decode"
          raw := raw+block.length
      IO.println s!"{w},{k},12,{checks},{total},{rows},{skipped},{raw}"
