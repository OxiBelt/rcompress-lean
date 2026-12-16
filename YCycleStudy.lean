import RCompress.Formats.Zstd.Reverse.AnchorRegret

open RCompress Zstd Zstd.Seq Backward.Anchor Cycle

def main : IO Unit := do
  IO.println "n,requests,assignments,guessed,charged,gap,clean"
  for n in [0,1,2,3,4,5,6,7,8,12,16,24,32,48,64] do
    let qs := reps chunk n
    let paths := assignments initial qs
    let lo := offsetPrice (predict initial qs)
    let hi := offsetPrice (reps actual n)
    unless paths == [(reps actual n,if n == 0 then initial else endReal)] &&
        hi == lo+16*n && clean initial qs == (n == 0) do
      throw <| IO.userError "cycle"
    IO.println s!"{n},{qs.length},{paths.length},{lo},{hi},{hi-lo},{clean initial qs}"
