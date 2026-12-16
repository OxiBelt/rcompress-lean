import RCompress.Algorithms.Waves.ProbeDispatch

open RCompress.LZ.Wave.Joint.Probe Normal

def main : IO Unit := do
  IO.println "n,header,fee,points,peak,total,checked_trees,checked_orders"
  for n in [:9] do
    let xs := Oracle.all n
    for (h,a) in [(0,1),(1,0),(1,1),(n+1,1),(3,2),(13,1)] do
      let got := DP.dispatch h a xs
      let vs := got.map (·.value)
      unless vs.length ≤ n+2 && vs.any (fun p => p.1 == min h (n*a)) do
        throw <| IO.userError "optimum"
      if n ≤ 3 then
        let ref := (Oracle.front h a xs).map (·.value)
        unless vs.length == ref.length && vs.all ref.contains do throw <| IO.userError "tree"
      if n ≤ 5 then
        let ref := (Normal.front h a xs).map (·.value)
        unless vs.length == ref.length && vs.all ref.contains do throw <| IO.userError "menu"
      for z in got do
        unless xs.all (fun x =>
          (List.finRange n).all fun i => z.tree.run x i == output x i) do
          throw <| IO.userError "policy"
        IO.println s!"{n},{h},{a},{vs.length},{z.value.1},{z.value.2},{decide (n ≤ 3)},{decide (n ≤ 5)}"
