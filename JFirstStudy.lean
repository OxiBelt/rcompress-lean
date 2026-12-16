import RCompress.Algorithms.Waves.ProbeScan

open RCompress.LZ.Wave.Joint.Probe

def main : IO Unit := do
  IO.println "edges,states,full_edge_first,until_hit,strict"
  for n in [:11] do
    let order := edges n
    let t := Tree.scan order
    let mut full := 0
    let mut early := 0
    let mut strict := 0
    for code in [:2^(n+1)] do
      let x := bits n code
      let p := t.path x
      let q := edgeFirst x
      unless (List.finRange n).all (fun i => t.run x i == output x i) &&
          p.all q.contains && valid x p && p.length == p.eraseDups.length do
        throw <| IO.userError "short"
      full := full+q.length
      early := early+p.length
      if p.length < q.length then strict := strict+1
    IO.println s!"{n},{2^(n+1)},{full},{early},{strict}"
