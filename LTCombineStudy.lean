import RCompress.Formats.Brotli.Scalars.MaskAlgebra

open RCompress Brotli Brotli.Scalars

def samples (xs : List Mask) : Nat → List (List Mask)
  | 0 => [[]]
  | n+1 => (samples xs n).flatMap fun t => xs.map (·::t)

def main : IO Unit := do
  IO.println "length,words,infeasible,proper,cutChecks"
  let masks : List Mask := [.reject,.any,.low7 1,.low7 2,.low11 129,.only 2177,.only 1]
  for n in [:6] do
    let words := samples masks n
    let mut empty := 0
    let mut proper := 0
    for xs in words do
      let v := Mask.combine xs
      unless Mask.combine xs.reverse == v && Mask.combine (xs++xs) == v do
        throw <| IO.userError "algebra"
      if v == .reject then empty := empty+1
      else if v != .any then proper := proper+1
      for i in [:n+1] do
        unless (Mask.combine (xs.take i)).meet (Mask.combine (xs.drop i)) == v do
          throw <| IO.userError "cuts"
    IO.println s!"{n},{words.length},{empty},{proper},{words.length*(n+1)}"
