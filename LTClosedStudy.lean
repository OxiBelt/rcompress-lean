import RCompress.Formats.Brotli.Scalars.StateCode

open RCompress Brotli Brotli.Scalars

def main : IO Unit := do
  IO.println "class,first,last,states,transitions,emptyAfter"
  let bounds := [0,1,2,130,2178,67714]
  let actions : List Mask := [.any,.reject,.low7 43,.low11 43,.low11 171,.only 43,.only 65535]
  for n in [:5] do
    let low := bounds[n]!
    let high := bounds[n+1]!
    let mut empty := 0
    for i in [low:high] do
      let k : Mask.Code := ⟨i%67714,Nat.mod_lt _ (by decide)⟩
      let a := Mask.unpack k
      unless a.pack == k do throw <| IO.userError "bijection"
      for t in actions do
        let y := Mask.unpack (Mask.stepCode k t)
        unless y == a.meet t do throw <| IO.userError "refinement"
        if y == .reject then empty := empty+1
    IO.println s!"{n},{low},{high-1},{high-low},{(high-low)*actions.length},{empty}"
