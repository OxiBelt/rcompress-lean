import RCompress.Algorithms.Waves.ProbeCertificates

open RCompress.LZ.Wave.Joint.Probe

def main : IO Unit := do
  IO.println "edges,pairs,certificates,hidden_header,missing_edge"
  for n in [:7] do
    let choices := List.range (2^(n+1))
    let mut good := 0
    let mut hidden := 0
    let mut sparse := 0
    for v in choices do
      let x := bits n v
      let answer := (List.finRange n).map (output x)
      for c in choices do
        let qs := visible n c
        let reference := choices.all fun u =>
          let y := bits n u
          !(qs.all (fun j => x j == y j)) || (List.finRange n).map (output y) == answer
        unless valid x qs == reference do throw <| IO.userError "certificate"
        if reference then
          good := good+1
          if !(qs.contains none) then hidden := hidden+1
          if !((edges n).all qs.contains) then sparse := sparse+1
    IO.println s!"{n},{choices.length^2},{good},{hidden},{sparse}"
