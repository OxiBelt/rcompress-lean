import RCompress.Algorithms.Waves.ProbeOperations

open RCompress.LZ.Wave.Joint.Probe Normal
def main : IO Unit := do
  IO.println "n,candidates,comparisons,ceiling,retained,limit"
  for n in [:13] do
    let xs := List.replicate 10 (bits n 5) ++ List.replicate 10 (bits n 6) ++ [bits n 1,bits n 2]
    let g := DP.fill xs (2^n)
    let mut work := 0
    let mut proposed := 0
    let mut kept := 0
    for m in [:g.size] do
      let qs := DP.subset n m
      let size := (DP.pending xs qs).length
      let selections := qs.flatMap fun j =>
        (DP.load g (DP.clear m j)).map (DP.prepend size j)
      let xs := DP.load g m
      let order := DP.compare n
      unless selections.length ≤ qs.length^2 &&
          (qs.isEmpty || order.prune selections == xs) do throw <| IO.userError "row"
      proposed := proposed+selections.length
      work := work+order.cost selections
      kept := kept+xs.length
    let bound := 2^n*n^4
    let space := n*2^n/2+2^n
    unless proposed+work ≤ bound && kept ≤ space do throw <| IO.userError "total"
    IO.println s!"{n},{proposed},{work},{bound},{kept},{space}"
