import RCompress.Algorithms.Waves.ProbeSubsets

open RCompress.LZ.Wave.Joint.Probe Normal.DP
def main : IO Unit := do
  IO.println "n,states,transitions,largest_layer"
  for n in [:14] do
    let ss := subsets (edges n)
    let layers := (List.range (n+1)).map (layer ss)
    let sizes := layers.map List.length
    let links := (ss.map List.length).sum
    unless ss.length == 2^n && sizes.sum == ss.length && sizes.reverse == sizes &&
        2*links == n*ss.length do throw <| IO.userError "subset"
    IO.println s!"{n},{ss.length},{links},{sizes.max?.getD 0}"
