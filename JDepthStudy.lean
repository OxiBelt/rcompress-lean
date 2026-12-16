import RCompress.Algorithms.Waves.ProbeDepth

open RCompress.LZ.Wave.Joint.Probe Normal
def main : IO Unit := do
  IO.println "n,training,plans,queries,maximum"
  for n in [:10] do
    for xs in [[],[blank n],List.replicate 9 (bits n 5) ++ [bits n 2,bits n 6]] do
      let ys := DP.dispatch 5 1 xs
      let mut total := 0
      let mut maximum := 0
      for z in ys do
        for x in Oracle.all n do
          let path := z.tree.path x
          unless path.length ≤ n+1 && path == path.eraseDups &&
              (List.finRange n).all (fun i => z.tree.run x i == output x i)
            do throw <| IO.userError "unseen"
          total := total+path.length
          maximum := max maximum path.length
      IO.println s!"{n},{xs.length},{ys.length},{total},{maximum}"
