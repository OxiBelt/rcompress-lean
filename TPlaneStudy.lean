import RCompress.Formats.Container.TilePlane

open RCompress RCompress.Container Tiles Tiles.Density

def ceilBits (v : Nat) := (v+stride-1)/stride

def main : IO Unit := do
  IO.println "first,last,compared,unique,coarse_waste,min_scaled_distance"
  for (a,b) in [(463,511),(512,1023),(1024,4095),(4096,16383),(16384,32767),(65536,65663),
      (262144,262271)] do
    let mut row := roll base a
    let mut unique := 0
    let mut wasted := 0
    let mut gap := stride
    for i in [a:b+1] do
      let need := (row.here-1).log2+1
      let low := lowerRate*i-biasHi
      let high := 2+upperRate*i-biasLo
      unless ceilBits low ≤ need && need ≤ ceilBits high do throw <| IO.userError "window"
      if ceilBits low == ceilBits high then unique := unique+1
      gap := min gap (min (low%stride) (stride-high%stride))
      wasted := wasted + (estimate i - need)
      row := row.step
    IO.println s!"{a},{b},{b+1-a},{unique},{wasted},{gap}"
