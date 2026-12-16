import RCompress.Formats.Brotli.Scalars.ReductionBounds

open RCompress Brotli Brotli.Scalars

def main : IO Unit := do
  IO.println "n,mode,queries,maxWork,maxDepth,serialChecks,parallelJoins,firstOnlyBytes"
  for n in [:32] do
    for every in [false,true] do
      let mut work := 0
      let mut depth := 0
      let mut visits := 0
      let mut total := 0
      let mut tail := 0
      for i in [:128] do
        let xs := (List.range n).map fun j => UInt8.ofNat (if i < 32 then i+j else i*7+j*59)
        let actual := wire every 1234 xs
        for ys in [actual,actual.reverse,actual.dropLast,actual.set 0 248] do
          let t := Mask.tree every xs ys
          let cost := Mask.cost every .any xs ys
          unless t.execute == Mask.scan every .any xs ys && t.work ≤ 30 && t.depth ≤ 5 do
            throw <| IO.userError "lanes"
          visits := visits+cost.pairs
          tail := tail+cost.suffix
          total := total+t.work
          work := max work t.work
          depth := max depth t.depth
      IO.println s!"{n},{every},512,{work},{depth},{visits},{total},{tail}"
