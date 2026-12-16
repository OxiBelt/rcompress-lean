import RCompress.Formats.Deflate.Coupled.NibbleDistribution

open RCompress Deflate.Coupled.Nibble Deflate.Coupled.Nibble.Probe

def main : IO Unit := do
  IO.println "workload,windows,method,byte_reads,dependent_rounds,pareto"
  let all := List.finRange 242
  for (name,traffic) in [("uniform",all),("low",all.take 93),("center",(all.drop 103).take 36),
      ("high",all.drop 149),("hot103",List.replicate 300 103 ++ all),
      ("hot139",List.replicate 300 139 ++ all),("six",(List.range 6).map origin)] do
    let n := traffic.length
    let a := total traffic adaptive.cost
    let b := total traffic shortCost
    let points := [("fixed",3*n,n),("adaptive",a,a),("shortcut",b,(b+n)/2)]
    for (method,r,d) in points do
      let better := points.any (fun (_,s,h) => s ≤ r && h ≤ d && (s < r || h < d))
      IO.println s!"{name},{n},{method},{r},{d},{!better}"
  for a in all do
    unless shortcut (Packed.direct a) == a.val do throw <| IO.userError "dispatch"
