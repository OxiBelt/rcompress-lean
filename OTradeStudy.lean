import RCompress.Formats.Container.PlacementTrade

open RCompress RCompress.Container RCompress.Container.Placement RCompress.Container.Placement.Trade

def main : IO Unit := do
  IO.println "file,cuts,valid,pairs,earlier_no_larger,later_no_slower,least_queue,least_bytes"
  for (name,ps) in Batch.Gaps.groups do
    let mut values : Array Trade.Cost := #[]
    for k in [0:ps.length+1] do
      let s := Batch.gap ps (ps.length-k)
      if let some xs := s.emit {} then
        let some d := s.pick | throw <| IO.userError "choice"
        let c := measured s {} d
        let predicted := estimate s (solve s.template)
        unless c == predicted && xs.length == c.bytes && c.available ≤ xs.length &&
            (inspect {} xs).isSome do throw <| IO.userError "metrics"
        values := values.push c
    let mut pairs := 0
    let mut early := 0
    let mut late := 0
    for i in [0:values.size] do
      for j in [i+1:values.size] do
        let a := values[i]!
        let b := values[j]!
        unless a.available+b.bytes ≤ b.available+a.bytes do throw <| IO.userError "order"
        if a.bytes ≤ b.bytes then
          unless a.available ≤ b.available do throw <| IO.userError "earlier"
          early := early+1
        if b.available ≤ a.available then
          unless b.bytes ≤ a.bytes do throw <| IO.userError "later"
          late := late+1
        pairs := pairs+1
    let q := ((values.toList.map Trade.Cost.queue).min?).getD 0
    let n := ((values.toList.map Trade.Cost.bytes).min?).getD 0
    IO.println s!"{name},{ps.length+1},{values.size},{pairs},{early},{late},{q},{n}"
