import RCompress.Formats.Deflate.Learned.LearnedRunBuckets

open RCompress LZ Wave Wave.Joint Deflate Deflate.Learned

def main : IO Unit := do
  IO.println "fresh,width,bit_prices,max_per_size,byte_prices,best_issues"
  for f in [false,true] do
    let b := Learned.Run.book f
    for w in [1,2,4,8,16,32,64,70,71,128] do
      let r := {Learned.Run.query f with width := w}
      let xs := Reach.schedule b .widths .binary r
      let ys := (project xs).map bytePrice
      let bits := xs.map Solution.price
      let group := bits.filter (fun p => (roundPrice p).1 == 29)
      unless group.length == bits.length && group.length ≤ 8 && ys.length == 1 &&
          (w < r.source.length || (bits.length == 8 && (Learned.Run.points f).all bits.contains)) do
        throw <| IO.userError "cardinality"
      IO.println s!"{f},{w},{bits.length},{group.length},{ys.length},{(ys.headD (0,0)).2}"
