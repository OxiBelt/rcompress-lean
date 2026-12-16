import RCompress.Algorithms.Waves.ProbePenalty

open RCompress.LZ.Wave.Joint.Probe Normal

def main : IO Unit := do
  IO.println "n,header,fee,inputs,relevant,peak,residual,ordered"
  for n in [:10] do
    let xs := Oracle.all n
    let qs := (edges n).reverse
    let t := Tree.scan qs
    for (h,a) in [(1,1),(3,7),(32,1),(0,2),(7,0)] do
      let mut base := 0
      let mut variableCost := 0
      let mut peak := 0
      for x in xs do
        let value := penalty h a qs x
        unless value == Regret h a t x && value ≤ n*a do throw <| IO.userError "penalty"
        peak := max peak value
        base := base + residual h a x
        if relevant x then variableCost := variableCost+rank x qs*a
      IO.println s!"{n},{h},{a},{xs.length},{(xs.filter relevant).length},{peak},{base},{variableCost}"
