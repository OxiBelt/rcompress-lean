import RCompress.Formats.Deflate.Learned.LearnedRunWeight

open RCompress LZ Deflate Deflate.Learned

def tilings : Nat → List (List Token)
  | 0 => [[]]
  | n+1 =>
    let literal := (tilings n).map (Token.lit 0 :: ·)
    if 9 ≤ n then literal ++ (tilings (n-9)).map (Token.copy 1 10 :: ·)
    else literal

def main : IO Unit := do
  IO.println "fresh,length,paths,minimum,maximum"
  for f in [false,true] do
    let b := Learned.Run.book f
    for n in [0,1,9,10,11,18,20,24,27] do
      let ts := tilings n
      let prices := ts.map fun xs => b.bitCount xs
      for xs in ts do
        let k := Learned.Run.count xs
        unless k*10 ≤ n && b.bitCount xs + k == b.fixed+n &&
            xs.all b.enabled do throw <| IO.userError "cover"
      IO.println s!"{f},{n},{ts.length},{prices.min?.getD 0},{prices.max?.getD 0}"
