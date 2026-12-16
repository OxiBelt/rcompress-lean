import RCompress.Algorithms.Waves.ProbeTrees

open RCompress.LZ.Wave.Joint.Probe Oracle

def main : IO Unit := do
  IO.println "edges,states,fuel,candidates,min_tests,max_tests"
  for n in [:4] do
    let xs := (List.range (2^(n+1))).map (bits n)
    for fuel in [:n+2] do
      let ts := trees fuel (none :: edges n) xs
      let mut least := n+1
      let mut most := 0
      for t in ts do
        for x in xs do
          let len := (t.path x).length
          unless len ≤ fuel && (List.finRange n).all (fun i => t.run x i == output x i) do
            throw <| IO.userError "truth table"
          least := min least len
          most := max most len
      if ts.isEmpty then least := 0
      IO.println s!"{n},{xs.length},{fuel},{ts.length},{least},{most}"
