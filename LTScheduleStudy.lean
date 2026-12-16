import RCompress.Formats.Brotli.Scalars.ParallelConstraints

open RCompress Brotli Brotli.Scalars

def main : IO Unit := do
  IO.println "fields,joins,depth,capacity,serial,decision"
  for n in [:257] do
    let xs := (List.range n).map fun i => Mask.select 2048 ((i%2)*2047)
    let t := Mask.balanced xs
    unless t.leaves == xs && t.execute == Mask.combine xs && t.work == n-1 &&
        n ≤ 2^t.depth && (t.depth == 0 || 2^(t.depth-1) < n) do
      throw <| IO.userError "balanced"
    IO.println s!"{n},{t.work},{t.depth},{2^t.depth},{n-1},{t.execute.step}"
