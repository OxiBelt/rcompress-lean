import RCompress.Formats.Container.TileAggregateWidth

open RCompress RCompress.Container Tiles Tiles.Aggregate

def main : IO Unit := do
  IO.println "first,last,checks,rounding_corrections,max_width,peak_separate,peak_saved"
  for (a,b) in [(0,3),(4,458),(459,8191),(8192,32767),(65536,65599),(262144,262207)] do
    let mut z := roll base a
    let mut misses := 0
    let mut peak := 0
    let mut separate := 0
    let mut saved := 0
    for n in [a:b+1] do
      let total := (z.step.three-1)/2
      let actual := if total == 1 then 0 else (total-1).log2+1
      let bits := need n
      let old := Density.fast n + (if n == 0 then 0 else n.log2+1)
      unless actual == bits && bits ≤ old do throw <| IO.userError "bit threshold"
      if bits != Density.fast (n+4)-1 then misses := misses+1
      peak := max peak bits
      separate := max separate old
      saved := max saved (old-bits)
      z := z.step
    IO.println s!"{a},{b},{b+1-a},{misses},{peak},{separate},{saved}"
