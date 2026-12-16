import RCompress.Formats.Deflate.Learned.LearnedLast

open RCompress LZ Wave Wave.Local.Skip Deflate Deflate.Learned

def main : IO Unit := do
  let h := List.replicate 8 (0 : UInt8)
  let books := [trained [],trained [.lit 0],trained [.copy 1 3],trained [.copy 2 8],
    trained [.copy 1 17],trained [.copy 4 258],Learned.dense]
  IO.println "book,mode,trials,final_skips,gap_sum"
  for (b,id) in books.zipIdx do
    for (mode,k) in options.zipIdx do
      let mut stops := 0
      let mut total := 0
      for n in [0,1,2,3,4,5,7,8,9,12,15,16,17,18,19,31,32] do
        let r : Learned.Request := ⟨h,List.replicate n 0,7,3,4,16⟩
        let p := Reach.plan b .widths r
        let s := quick (search p.support 9 mode)
        let q : Reach.State := Cache.init p.window
        unless p.gap s 0 q == 0 do throw <| IO.userError "last"
        let start := q.put 0 (p.build 0 q)
        let j := p.gap s 1 start
        unless j ≤ n do throw <| IO.userError "overrun"
        total := total+j
        if j = n && 0 < n then
          stops := stops+1
          unless (Quote.masked b .widths r).isEmpty do throw <| IO.userError "premature"
      IO.println s!"{id},{k},17,{stops},{total}"
