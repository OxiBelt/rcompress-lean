import RCompress.Formats.Zstd.Reverse.DemandCurve

open RCompress LZ Zstd Backward

def main : IO Unit := do
  IO.println "alphabet,catalog,zero,one,two,three,four,hard"
  for n in [:15] do
    let ds := List.range' 1 n
    let keys := Alphabet.menu ds
    let mut counts := Array.replicate 5 0
    for (q,k) in keys do
      let size := (Short.build q k).length
      unless size ≤ 4 && Short.needFour (q,k) == (size == 4) do throw <| IO.userError "depth"
      counts := counts.set! size (counts[size]!+1)
    unless counts[4]! == n*(n-1)^2 && counts[4]! == (Short.hard ds).length &&
        counts[0]! == 1 && counts[1]! == 3*n &&
        counts[2]! == 6*n*n+3*n do throw <| IO.userError "count"
    IO.println s!"{n},{keys.length},{counts[0]!},{counts[1]!},{counts[2]!},{counts[3]!},{counts[4]!},{(Short.hard ds).length}"
