import RCompress.Formats.Deflate.Learned.LearnedWalk

open RCompress LZ Wave Wave.Local.Skip Deflate Deflate.Learned

def main : IO Unit := do
  let h := List.replicate 8 (0 : UInt8)
  let books := [trained [],trained [.lit 0],trained [.copy 1 3],trained [.copy 2 8],
    trained [.copy 1 17],trained [.copy 4 258],Learned.dense]
  IO.println "book,mode,cases,positions,rows,skips,blanks,calls"
  for (b,id) in books.zipIdx do
    for (mode,k) in options.zipIdx do
      let mut positions := 0
      let mut stepped := 0
      let mut jumps := 0
      let mut blanks := 0
      let mut calls := 0
      for n in [0,1,2,3,4,5,7,8,9,12,15,16,17,18,19,31,32] do
        let r : Learned.Request := ⟨h,List.replicate n 0,7,3,4,16⟩
        let p := Reach.plan b .widths r
        let s := quick (search p.support 9 mode)
        let z := p.sweep s (n+1) 0 (Cache.init p.window)
        let expected := Reach.trace r p.rate (n+1)
        unless z.root == expected && z.rows+z.blanks == n+1 && z.jumps ≤ z.blanks &&
            z.rows ≤ z.calls && z.calls ≤ z.rows+1 && z.calls ≤ n+1 do
          throw <| IO.userError "charge"
        positions := positions+n+1
        stepped := stepped+z.rows
        blanks := blanks+z.blanks
        jumps := jumps+z.jumps
        calls := calls+z.calls
      IO.println s!"{id},{k},17,{positions},{stepped},{jumps},{blanks},{calls}"
