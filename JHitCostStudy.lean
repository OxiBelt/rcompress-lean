import RCompress.Algorithms.Waves.ProbePrefixCost

open RCompress.LZ.Wave.Joint.Probe Normal

def main : IO Unit := do
  IO.println "n,header,fee,trials,quiet,both,partial,charge"
  for n in [:6] do
    for (h,a) in [(0,1),(1,0),(1,1),(7,3)] do
      let mut silent := 0
      let mut full := 0
      let mut early := 0
      let mut sum := 0
      for qs in orders n do
        let tree := Tree.scan qs
        for x in Oracle.all n do
          let expected := if quiet x then n*a else if x none then h+n*a else h+rank x qs*a
          unless expected == cost h a (tree.path x) do throw <| IO.userError "position"
          if quiet x then silent := silent+1
          else if x none then full := full+1
          else early := early+1
          sum := sum+expected
      IO.println s!"{n},{h},{a},{silent+full+early},{silent},{full},{early},{sum}"
