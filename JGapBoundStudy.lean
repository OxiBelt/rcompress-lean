import RCompress.Formats.Deflate.Learned.LearnedIssueGap

open RCompress LZ Wave Wave.Joint Deflate Deflate.Learned
def main : IO Unit := do
  IO.println "n,width,cap,prices,minimum,maximum,gap,bound"
  for n in [3:7] do
    for w in [1,2,3,4,8] do
      for cap in [1,2,3,8] do
        let r := JointFixed.Request.full [0] (List.replicate n 0) 7 w cap
        let prices := product Seeded.studyBook r
        let counts := prices.map Prod.snd
        let lo := counts.min?.getD 0
        let hi := counts.max?.getD 0
        let bound := n-(n+w-1)/w
        unless !prices.isEmpty && lo*w ≥ n && hi ≤ n && hi-lo ≤ bound do
          throw <| IO.userError "lanes"
        IO.println s!"{n},{w},{cap},{prices.length},{lo},{hi},{hi-lo},{bound}"
