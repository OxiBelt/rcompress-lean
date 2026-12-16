import RCompress.Formats.Zstd.Reverse.IdentityDebt

open RCompress LZ Zstd Backward

def main : IO Unit := do
  IO.println "alphabet,states,free_identity,equal_identity,debt,tests,flat"
  for n in [1,2,3,4,5,6] do
    let ds := List.range' 1 n
    let domain := Alphabet.menu ds
    let mut free := 0
    let mut paired := 0
    let mut debt := 0
    let mut tests := 0
    let mut flat := 0
    for (q,k) in domain do
      if k == Link.same then
        if Cost.slots q == 0 then free := free+1
        else if Cost.adjacent q then paired := paired+1
        else debt := debt+1
      let z := some (q,k)
      for d in ds do
        for v in [0,1,2,3,d+3] do
          let t := if v = 0 then Token.lit 0 else .copy d 3
          let some (r,h) := Backward.advance t v z | continue
          tests := tests+1
          if Cost.extra r h > 0 then
            unless Cost.slots r ≤ Cost.slots q && (v == 0 || v > 3) do
              throw <| IO.userError "forced step"
            flat := flat+1
    IO.println s!"{n},{domain.length},{free},{paired},{debt},{tests},{flat}"
