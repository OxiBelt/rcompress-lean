import RCompress.Formats.Deflate.Learned.DistanceOrdinal

open RCompress LZ Deflate Deflate.Learned

def main : IO Unit := do
  IO.println "n,missing,active,distinct,peak_index,comparisons"
  for n in [0,1,3,6,9,18,37,64,127] do
    let ts := (List.range n).map fun i => Token.copy (1+((37*i*i+1)%32768)) 3
    let b := Training.train ts
    let gap := hole b
    let cost := rates b
    let mut peak := 0
    let mut tests := 0
    for p in cost do
      let j := Learned.index gap p
      unless j < 27 && restore gap j == p do throw <| IO.userError "price"
      peak := max peak j
      for q in cost do
        unless (decide (j ≤ Learned.index gap q)) == decide (p ≤ q) do
          throw <| IO.userError "order"
        tests := tests+1
    IO.println s!"{n},{gap},{cost.length},{cost.eraseDups.length},{peak},{tests}"
