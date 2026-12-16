import RCompress.Algorithms.Waves.ProbeMinimax

open RCompress.LZ.Wave.Joint.Probe

def main : IO Unit := do
  IO.println "n,header,edge,inputs,policy,peak,selected_total,header_total,edge_total"
  for n in [:9] do
    for (h,a) in [(0,0),(0,1),(1,0),(1,1),(4,1),(12,3),(32,1)] do
      let t := choose n h a
      let mut peak := 0
      let mut sum := 0
      let mut left := 0
      let mut right := 0
      for code in [:2^(n+1)] do
        let x := bits n code
        let regret := Regret h a t x
        unless valid x (t.path x) && (List.finRange n).all (fun j => t.run x j == output x j)
            do throw <| IO.userError "dispatch"
        peak := max peak regret
        sum := sum+regret
        left := left+loss h a x (headerFirst x)
        right := right+loss h a x (edgeFirst x)
      unless peak == min h (n*a) do throw <| IO.userError "bound"
      let label := if h ≤ n*a then "header" else "edges"
      IO.println s!"{n},{h},{a},{2^(n+1)},{label},{peak},{sum},{left},{right}"
