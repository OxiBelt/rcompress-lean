import RCompress.Formats.Zstd.Templates.TreeComparison

open RCompress Zstd Templates Huffman
def main : IO Unit := do
  IO.println "origin,fee,n,m,local,lookahead,minimum,loss"
  for a in ([0,2,5,10,19,32,50,79,122,188] : List Pairs.Origin) do
    let k := Reduction.bound a
    let n := 2*(5+k)
    for m in [n-1,n,n+1,1023,1024,16384,131072] do
      let options := [storedPair n m,6+storedCost n+installCost a m,
        6+installCost a n+storedCost m,6+installCost a n+reuseCost m]
      let value := lookAhead a n m
      unless options.min? == some value && immediate a n m == value+k do
        throw <| IO.userError "attainment"
      IO.println s!"{a.val},{k},{n},{m},{immediate a n m},{value},{value},{k}"
