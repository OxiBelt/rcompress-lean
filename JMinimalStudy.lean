import RCompress.Formats.Deflate.Learned.LearnedMinimal

open RCompress LZ Wave Wave.Joint Deflate Deflate.Learned
def main : IO Unit := do
  IO.println "total,preset,source,requests,nonempty,losses"
  for n in [:5] do
    for d in [:n+1] do
      let mut total := 0
      let mut good := 0
      let mut losses := 0
      for code in [:2^n] do
        let s := (List.range n).map (fun i => UInt8.ofNat (code/2^i%2))
        for w in [1,2,4] do
          let r := JointFixed.Request.full (s.take d) (s.drop d) 7 w 8
          let ps := product Round.studyBook r
          let bs := Joint.Oracle.pareto ps
          let ys := Joint.Oracle.pareto (ps.map roundPrice)
          total := total+1
          if !bs.isEmpty then good := good+1
          if bs.any (fun p => !(ys.contains (roundPrice p))) then losses := losses+1
      unless n ≥ 4 || losses = 0 do throw <| IO.userError "shorter"
      IO.println s!"{n},{d},{n-d},{total},{good},{losses}"
