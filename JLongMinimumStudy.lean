import RCompress.Formats.Deflate.Learned.LearnedRunMinimum

open RCompress LZ Wave Wave.Direct Deflate Deflate.Learned
def main : IO Unit := do
  IO.println "fresh,k,widths,strict,first_strict,largest_saving,smallest_cost,largest_cost"
  for f in [false,true] do
    for k in [:8] do
      let mut strict := 0
      let mut earliest := 0
      let mut saving := 0
      let mut lo := 72
      let mut hi := 0
      for w in [1:513] do
        let old := Period.cost w 1 (Learned.Run.plan f k)
        let now := Period.cost w 1 (Learned.Run.place f w k)
        unless now == Learned.Run.floor f w k && now ≤ old do
          throw <| IO.userError "attainability"
        if now < old then
          strict := strict+1
          if earliest == 0 then earliest := w
        saving := max saving (old-now)
        lo := min lo now
        hi := max hi now
      IO.println s!"{f},{k},512,{strict},{earliest},{saving},{lo},{hi}"
