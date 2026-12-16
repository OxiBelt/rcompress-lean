import RCompress.Algorithms.Waves.DirectOracle
import RCompress.Algorithms.Waves.ProbeRankRecursion

open RCompress.LZ.Wave.Joint.Probe Normal

def main : IO Unit := do
  IO.println "n,distribution,orderings,samples,peak,total"
  for n in [:7] do
    let xs := Oracle.all n
    let data := [xs.filter relevant,(List.range 90).map (fun i => bits n (3*i*i+7)),
      List.replicate 8 (bits n 1) ++ [bits n 6,bits n 10,bits n 12],
      [bits n 1,bits n 2,bits n 4],[],
      List.replicate 10 (bits n 5) ++ List.replicate 10 (bits n 6) ++ [bits n 1,bits n 2]]
    for (v,id) in data.zipIdx do
      let zs := DP.recursive n (edges n) v
      let scores := zs.map (·.value)
      let expected := RCompress.LZ.Wave.Joint.Oracle.pareto ((orders n).map (profile v))
      unless expected.length == scores.length && expected.all scores.contains &&
          zs.length ≤ n+1 do throw <| IO.userError "recursive"
      if id = 5 && n ≥ 3 then
        unless scores.contains (3,25) && scores.contains (2,33) && scores.length == 2 do
          throw <| IO.userError "trade"
      for z in zs do
        IO.println s!"{n},{id},{factorial n},{v.length},{z.value.1},{z.value.2}"
