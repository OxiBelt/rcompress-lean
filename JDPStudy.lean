import RCompress.Algorithms.Waves.ProbeTabulation

open RCompress.LZ.Wave.Joint.Probe Normal

def main : IO Unit := do
  IO.println "n,workload,states,inputs,points,peak,total"
  for n in [:11] do
    let data := [(List.range 32).map (fun i => bits n (i*37+3*i*i)),
      List.replicate 10 (bits n 5) ++ List.replicate 10 (bits n 6) ++ [bits n 1,bits n 2],
      [blank n],[]]
    for (v,id) in data.zipIdx do
      let ys := DP.solve v
      unless ys.all (fun z => z.order.length == n && (edges n).all z.order.contains &&
          profile v z.order == z.value) do throw <| IO.userError "program"
      if n ≤ 6 then
        let scores := ys.map (·.value)
        let expected := (DP.recursive n (edges n) v).map (·.value)
        unless scores.length == expected.length && expected.all scores.contains do
          throw <| IO.userError "reordered"
      for z in ys do
        IO.println s!"{n},{id},{2^n},{v.length},{ys.length},{z.value.1},{z.value.2}"
