import RCompress.Algorithms.Waves.ProbeCellCount

open RCompress.LZ.Wave.Joint.Probe Normal.DP

def main : IO Unit := do
  IO.println "n,subsets,lookups,list_tests,direct_slots,peak_layer"
  for n in [:12] do
    let sets := subsets (edges n)
    let mut prior : Bank n := [([],[])]
    let mut peak := 1
    let mut count := 0
    let mut tests := 0
    for d in [1:n+1] do
      let level := layer sets d
      for state in level do
        for j in state do
          let steps := comparisons (state.erase j) prior
          unless steps ≤ prior.length do throw <| IO.userError "lookup"
          tests := tests+steps
          count := count+1
      peak := max peak level.length
      prior := level.map (fun qs => (qs,[]))
    unless count == moves sets && 2*count == n*2^n do throw <| IO.userError "arcs"
    IO.println s!"{n},{sets.length},{count},{tests},{2^n},{peak}"
