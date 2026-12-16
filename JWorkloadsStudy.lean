import RCompress.Algorithms.Waves.ProbeWorkloads

open RCompress.LZ.Wave.Joint.Probe Normal

def main : IO Unit := do
  IO.println "n,case,samples,scored,orders,minimum,maximum,peak_low,peak_high"
  for n in [:6] do
    let qs := orders n
    let data := Oracle.all n
    let cases := [data, data++List.replicate 47 (bits n 1), data.filter (fun x => !quiet x),
      (List.range 113).map (fun i => bits n (i*i+11*i)),[blank n]]
    for (xs,id) in cases.zipIdx do
      let working := xs.filter relevant
      let mut scores := []
      for p in qs do
        let part := profile working p
        let t := Tree.scan p
        for (h,a) in [(0,1),(1,0),(1,1),(7,1),(9,3)] do
          unless liftScore h a xs part == Oracle.score h a t xs do
            throw <| IO.userError "projection"
        scores := part::scores
      let totals := scores.map Prod.snd
      let peaks := scores.map Prod.fst
      IO.println s!"{n},{id},{xs.length},{working.length},{qs.length},{totals.min?.getD 0},{totals.max?.getD 0},{peaks.min?.getD 0},{peaks.max?.getD 0}"
