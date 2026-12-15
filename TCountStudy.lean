import RCompress.Formats.Container.TileCounting

open RCompress RCompress.Container RCompress.Container.Tiles

def main : IO Unit := do
  IO.println "span,states,bits,checks,exhaustive"
  for n in List.range 21 ++ [32,48,64,128,256] do
    let m := count n
    let mut checks := 0
    unless (roll base n).here == m do throw <| IO.userError "recurrence"
    if n ≤ 20 then
      let grid := words n
      unless grid.length == m do throw <| IO.userError "count"
      for (xs,j) in grid.zipIdx do
        unless rank xs == j && decode n j == xs do throw <| IO.userError "order"
        checks := checks+1
    else
      for j in [0:33] do
        let k := (m-1)*j/32
        let xs := decode n k
        unless span xs == n && rank xs == k do throw <| IO.userError "inverse"
        checks := checks+1
    let bits := if m == 1 then 0 else (m-1).log2+1
    IO.println s!"{n},{m},{bits},{checks},{decide (n ≤ 20)}"
