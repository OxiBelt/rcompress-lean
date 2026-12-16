import RCompress.Algorithms.Waves.ProbeInclusion

open RCompress.LZ.Wave.Joint.Probe Oracle

def main : IO Unit := do
  IO.println "n,trees,header,scan,paths,strict,queries,after"
  for n in [:4] do
    let ts := library n
    let mut headerCount := 0
    let mut paths := 0
    let mut strict := 0
    let mut probes := 0
    let mut reduced := 0
    for t in ts do
      let trace := t.path (blank n)
      let head := trace.contains none
      let simpler := if head then Tree.inspect n else Tree.scan trace
      if head then headerCount := headerCount+1
      for x in Oracle.all n do
        let p := t.path x
        let q := simpler.path x
        unless (List.finRange n).all (fun i => simpler.run x i == output x i) &&
            q.all p.contains && q.length ≤ p.length do throw <| IO.userError "subset"
        if q.length < p.length then strict := strict+1
        paths := paths+1
        probes := probes+p.length
        reduced := reduced+q.length
    IO.println s!"{n},{ts.length},{headerCount},{ts.length-headerCount},{paths},{strict},{probes},{reduced}"
