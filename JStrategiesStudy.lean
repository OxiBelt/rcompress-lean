import RCompress.Algorithms.Waves.ProbeStrategies

open RCompress.LZ.Wave.Joint.Probe

def main : IO Unit := do
  IO.println "edges,inputs,header_saved,edge_saved,header_total,edge_total"
  for n in [:10] do
    let t := Tree.inspect n
    let u := Tree.priceFirst n
    let mut headerSaved := 0
    let mut edgeSaved := 0
    let mut h := 0
    let mut e := 0
    for code in [:2^(n+1)] do
      let x := bits n code
      let p := t.path x
      let q := u.path x
      unless p == headerFirst x && q == edgeFirst x &&
          (List.finRange n).all (fun i => t.run x i == output x i && u.run x i == output x i) do
        throw <| IO.userError "tree"
      if p.length < n+1 then headerSaved := headerSaved+1
      if q.length < n+1 then edgeSaved := edgeSaved+1
      h := h+p.length
      e := e+q.length
    IO.println s!"{n},{2^(n+1)},{headerSaved},{edgeSaved},{h},{e}"
