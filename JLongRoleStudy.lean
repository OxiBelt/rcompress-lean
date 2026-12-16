import RCompress.Formats.Deflate.Learned.LearnedRunPosition

open RCompress LZ Wave Wave.Direct Deflate Deflate.Learned
def main : IO Unit := do
  IO.println "width,copies,literal_prefix,actual,predicted,equal"
  for w in [4,8,16,32,64,70,71,128] do
    for n in [1:7] do
      for j in [0,1,2,5,10] do
        let ts := List.replicate j (Token.lit 0) ++ List.replicate n (.copy 1 10) ++
          List.replicate (70-j-10*n) (.lit 0)
        let got := Period.cost w 1 ts
        let predicted := Learned.Run.seed (ts.headD (.lit 0))+10*n
        unless w < 70 || got == predicted do throw <| IO.userError "seed"
        IO.println s!"{w},{n},{j},{got},{predicted},{got == predicted}"
