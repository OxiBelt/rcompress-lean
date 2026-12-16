import RCompress.Formats.Deflate.Learned.LearnedRunSpread

open RCompress LZ Wave Wave.Direct Deflate Deflate.Learned
def main : IO Unit := do
  IO.println "w,copies,literals,grouped,spread,improvements,max_saving"
  for w in [1,2,3,4,5,8,16,32,64,71,128] do
    for k in [1:8] do
      let mut old := 0
      let mut new := 0
      let mut improved := 0
      let mut saved := 0
      for m in [:71-10*k] do
        let first := Learned.Run.body k m
        let other := Token.copy 1 10 :: Learned.Run.spread w (k-1) m
        let x := Period.cost w 1 first
        let y := Period.cost w 1 other
        unless y == 10*k + (m-(k-1)*(w-1))/w && y ≤ x do
          throw <| IO.userError "spread"
        old := old+x
        new := new+y
        if y < x then improved := improved+1
        saved := max saved (x-y)
      IO.println s!"{w},{k},{70-10*k},{old},{new},{improved},{saved}"
