import RCompress.Formats.Zstd.Joint.CountCeilings

open RCompress Zstd.Joined Stored Compact Box

def main : IO Unit := do
  IO.println "uniform,ceiling,positive_literals,probes,increased,hit_boundary"
  for u in [false,true] do
    let k := litKind u
    for top in [1,31,32,64,4096,8192,32768] do
      let mut probes := 0
      let mut moved := 0
      let mut edge := 0
      for x in [0,29,4095] do
        let a := k.code top x
        for y in [0,1,31,4090] do
          let b := k.code top y
          let points := (top :: Compact.Context.rightEnds u b).filter (fun q =>
            decide (0 < q ∧ q ≤ top))
          let values := points.map fun q => (q,adjustment k a b q)
          probes := probes + values.length
          for l in [1:top+1] do
            let price := adjustment k a b l
            let some (q,_) := values.find? (fun (q,v) => l ≤ q && price ≤ v)
              | throw <| IO.userError "ceiling"
            if l < q then moved := moved+1
            if q != top then edge := edge+1
      IO.println s!"{u},{top},{12*top},{probes},{moved},{edge}"
