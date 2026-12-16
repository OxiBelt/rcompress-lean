import RCompress.Formats.Brotli.Scalars.CompletionTest

open RCompress Brotli Brotli.Scalars

def main : IO Unit := do
  IO.println "class,states,queries,accept,reject"
  let cuts := [0,1,2,130,2178,67714]
  for k in [:5] do
    let l := cuts[k]!
    let r := cuts[k+1]!
    let mut yes := 0
    let mut total := 0
    for i in [l:r] do
      let a := Mask.unpack ⟨i%67714,Nat.mod_lt _ (by decide)⟩
      for p in [a.first,Mask.first (.only ⟨(a.key+1)%65536,Nat.mod_lt _ (by decide)⟩),32768] do
        let x := a.input ++ (Mask.only p).before
        let y := a.target ++ (Mask.only p).after
        let success := (replay true x y).isSome
        unless x.length == 7 && y.length == 7 && success == decide (a.Allows p) do
          throw <| IO.userError "separation"
        if success then yes := yes+1
        total := total+1
    IO.println s!"{k},{r-l},{total},{yes},{total-yes}"
