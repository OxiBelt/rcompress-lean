import RCompress.Formats.Deflate.Learned.LearnedRunBudget

open RCompress LZ Wave Wave.Joint Deflate Deflate.Learned
def main : IO Unit := do
  IO.println "fresh,width,tests,accepted_bits,accepted_bytes,bits_only_misses"
  for f in [false,true] do
    let b := Learned.Run.book f
    for w in [1,2,3,4,8,16,32,64,70,71,128] do
      let r := Learned.Run.atWidth f w
      let xs := Reach.schedule b .widths .single r
      let ys := (project xs).map bytePrice
      let mut total := 0
      let mut accepted := 0
      let mut wire := 0
      let mut lost := 0
      for bits in [216:241] do
        for cap in [:73] do
          let exact := Learned.Run.decideRun f w bits cap
          let bytes := (bits+7)/8
          let rounded := decide (29 ≤ bytes ∧ (r.source.length+w-1)/w ≤ cap)
          unless exact == xs.any (fun x => x.price.1 ≤ bits && x.price.2 ≤ cap) &&
              rounded == ys.any (fun y => y.1 ≤ bytes && y.2 ≤ cap) do
            throw <| IO.userError "feasibility"
          total := total+1
          if exact then accepted := accepted+1
          if rounded then wire := wire+1
          if rounded && !exact then lost := lost+1
      IO.println s!"{f},{w},{total},{accepted},{wire},{lost}"
