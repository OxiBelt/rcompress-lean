import RCompress.Formats.Deflate.Learned.LearnedRunGrowth

open RCompress Deflate Deflate.Learned

def main : IO Unit := do
  IO.println "fresh,width,first,last,min_step,max_step"
  for f in [false,true] do
    for w in [1,2,3,4,5,8,16,32,64,70,71,128,1024] do
      let costs := Learned.Run.floor f w
      let deltas := (List.range 7).map (fun i => costs (i+1)-costs i)
      unless deltas.all (fun d => if w = 1 then d == 0 else 4 ≤ d && d ≤ 10)
        do throw <| IO.userError "delta"
      IO.println s!"{f},{w},{costs 0},{costs 7},{deltas.min?.getD 0},{deltas.max?.getD 0}"
