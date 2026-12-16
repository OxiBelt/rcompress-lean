import RCompress.Formats.Zstd.Reverse.OffsetRealization

open RCompress LZ Zstd Backward

def main : IO Unit := do
  IO.println "alphabet,paths,tests,accepted,initial,raw_decodes"
  for n in [1,2,3,4,5,8] do
    let choices := List.range' 1 n
    let domain := Alphabet.menu choices
    let mut checks := 0
    let mut good := 0
    let mut starts := 0
    let mut bytes := 0
    for (q,k) in domain do
      let xs := Short.build q k
      let z := expand (Backward.compile xs)
      let h := List.replicate n (0 : UInt8)
      let out := List.replicate (Backward.Cost.span xs) (0 : UInt8)
      unless (Backward.run (q.fill 1) 1 xs).isSome &&
          LZ.decode ⟨131071,3,131072⟩ h (xs.map Prod.fst) == some out do
        throw <| IO.userError "model"
      bytes := bytes+1
      for (r,slot) in [Zstd.initial,q.fill 1,q.fill 2,⟨2,2,2⟩].zipIdx do
        for l in [0,1,17] do
          let a := Backward.run r l xs
          unless a.isSome == decide (z.Holds l r) do throw <| IO.userError "assignment"
          checks := checks+1
          if a.isSome then good := good+1
          if l == 0 && slot == 0 && a.isSome then starts := starts+1
    IO.println s!"{n},{domain.length},{checks},{good},{starts},{bytes}"
