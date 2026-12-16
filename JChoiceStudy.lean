import RCompress.Algorithms.Waves.ProbeTranscript

open RCompress.LZ.Wave.Joint.Probe

def main : IO Unit := do
  IO.println "n,queries,inputs,comparisons,agreeing_inputs,matching_outputs"
  for n in [:6] do
    let all := (List.range (2^(n+1))).map (bits n)
    for qs in [edges n,[none]++edges n,(edges n).reverse++[none],none::none::edges n] do
      let tree := Tree.collect qs (fun s => .done (output s))
      let mut same := 0
      let mut leaves := 0
      for x in all do
        let expected := Tree.capture qs x
        unless tree.path x == qs &&
            (List.finRange n).all (fun i => tree.run x i == output expected i) do
          throw <| IO.userError "capture"
        for y in all do
          if qs.all (fun j => x j == y j) then
            same := same+1
            unless tree.path x == tree.path y do throw <| IO.userError "path"
          if (List.finRange n).all (fun i => tree.run x i == tree.run y i) then leaves := leaves+1
      IO.println s!"{n},{qs.length},{all.length},{all.length^2},{same},{leaves}"
