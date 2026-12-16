import RCompress.Formats.Deflate.Learned.LearnedRunLanes

open RCompress LZ Wave Wave.Direct Deflate Deflate.Learned

def main : IO Unit := do
  IO.println "width,copies,layouts,lower,best,worst,above"
  for w in [1,2,3,4,8,16,24,32,64,70,128] do
    for k in [:8] do
      let spare := 70-10*k
      let bound := (70+k*(9*(w-1))+w-1)/w
      let mut lo := 71
      let mut hi := 0
      let mut larger := 0
      for i in [:spare+1] do
        let ts := List.replicate i (Token.lit 0) ++ Learned.Run.body k (spare-i)
        let n := Period.cost w 1 ts
        unless bound ≤ n do throw <| IO.userError "lower"
        lo := min lo n
        hi := max hi n
        if bound < n then larger := larger+1
      IO.println s!"{w},{k},{spare+1},{bound},{lo},{hi},{larger}"
