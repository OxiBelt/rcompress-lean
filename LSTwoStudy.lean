import RCompress.Formats.Brotli.Scalars.ShortestUndo

open RCompress Brotli Brotli.Scalars

def main : IO Unit := do
  let patterns : List Bytes := [[128,255],[65],[193,63],[225,127,0],[245,33,129,242],[128,245,97,98,99]]
  IO.println "source,all,period,zero,one,two"
  for (xs,k) in patterns.zipIdx do
    for every in [false,true] do
      let mut count := Array.replicate 3 0
      for i in [:65536] do
        let p : Parameter := ⟨i%65536,Nat.mod_lt _ (by decide)⟩
        let ys := Scalars.wire every p xs
        let ps := undo every p xs
        unless perform every ps ys == xs && ps.length ≤ 2 &&
            ps.length == (if xs == ys then 0 else if (inferShift every ys xs).isSome then 1 else 2) do
          throw <| IO.userError "shortest"
        count := count.modify ps.length (·+1)
      IO.println s!"{k},{every},{period every xs},{count[0]!},{count[1]!},{count[2]!}"
