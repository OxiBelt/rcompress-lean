import RCompress.Algorithms.Waves.ProbePrefix

open RCompress.LZ.Wave.Joint.Probe Normal

def main : IO Unit := do
  IO.println "n,orders,tests,positive,rank_sum"
  for n in [:7] do
    let xs := orders n
    let mut count := 0
    let mut total := 0
    for qs in xs do
      let t := Tree.scan qs
      for c in [:2^n] do
        let x := bits n c
        let len := min n (qs.findIdx x + 1)
        unless rank x qs == len do throw <| IO.userError "rank"
        if c != 0 then
          unless t.path x == qs.take len ++ [none] do throw <| IO.userError "order"
          count := count+1
        total := total+len
    IO.println s!"{n},{xs.length},{xs.length*2^n},{count},{total}"
