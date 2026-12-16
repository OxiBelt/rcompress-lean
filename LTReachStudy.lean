import RCompress.Formats.Brotli.Scalars.ClassWitness

open RCompress Brotli Brotli.Scalars

def main : IO Unit := do
  IO.println "class,first,last,states,sourceBytes,targetBytes"
  let cuts := [0,1,2,130,2178,67714]
  for k in [:5] do
    let l := cuts[k]!
    let r := cuts[k+1]!
    let mut n := 0
    for i in [l:r] do
      let x := Mask.unpack ⟨i%67714,Nat.mod_lt _ (by decide)⟩
      let t := x.before
      let u := x.after
      n := n+t.length
      unless t.length == u.length && width t == t.length && t.length ≤ 3 &&
          Mask.check t u == x && Mask.scan true .any t u == x do
        throw <| IO.userError "reach"
    IO.println s!"{k},{l},{r-1},{r-l},{n},{n}"
