import RCompress.Algorithms.Waves.ProbeArray

open RCompress.LZ.Wave.Joint.Probe Normal
def main : IO Unit := do
  IO.println "case,n,slots,rows,largest,candidates,output,checked_list"
  for n in [:14] do
    let base := (List.range 29).map (fun i => bits n ((i+1)*31+89*i*i))
    let one := (base ++ List.replicate 4 (bits n 5) ++ List.replicate 3 (bits n 6)).filter relevant
    let two := List.replicate 10 (bits n 5) ++ List.replicate 10 (bits n 6) ++ [bits n 1,bits n 2]
    for (xs,id) in [one,two].zipIdx do
      let grid := DP.fill xs (2^n)
      let zs := DP.load grid (2^n-1)
      let mut stored := 0
      let mut peak := 0
      let mut incoming := 0
      for m in [:grid.size] do
        let row := DP.load grid m
        unless !row.isEmpty && row.length ≤ n+1 do throw <| IO.userError "size"
        peak := max peak row.length
        stored := stored+row.length
        for j in DP.subset n m do
          incoming := incoming+(DP.load grid (DP.clear m j)).length
      unless zs.all (fun z => profile xs z.order == z.value) do throw <| IO.userError "order"
      if n ≤ 10 then
        unless zs == DP.solve xs do throw <| IO.userError "index"
      if id == 1 && 3 ≤ n then
        unless peak ≥ 2 && zs.length == 2 do throw <| IO.userError "width"
      IO.println s!"{id},{n},{grid.size},{stored},{peak},{incoming},{zs.length},{decide (n ≤ 10)}"
