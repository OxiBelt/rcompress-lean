import RCompress.Algorithms.Waves.ProbeRegret

open RCompress.LZ.Wave.Joint.Probe

def main : IO Unit := do
  IO.println "edges,header,fee,inputs,header_peak,edges_peak,header_sum,edges_sum"
  for n in [:11] do
    let words := List.range (2^(n+1))
    for (h,a) in [(0,1),(1,0),(1,1),(3,2),(7,1),(12,1)] do
      let mut left := 0
      let mut right := 0
      let mut sumH := 0
      let mut sumE := 0
      for code in words do
        let x := bits n code
        let l := loss h a x (headerFirst x)
        let r := loss h a x (edgeFirst x)
        unless valid x (headerFirst x) && valid x (edgeFirst x) do throw <| IO.userError "probe"
        left := max left l
        right := max right r
        sumH := sumH+l
        sumE := sumE+r
      unless left == h && right == n*a do throw <| IO.userError "peak"
      IO.println s!"{n},{h},{a},{words.length},{left},{right},{sumH},{sumE}"
