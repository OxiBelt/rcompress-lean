import RCompress.Algorithms.Waves.ProbeOptimal

open RCompress.LZ.Wave.Joint.Probe Oracle

def main : IO Unit := do
  IO.println "n,header,edge,minimax,frontier_points,selected_total,best_at_minimax,best_total"
  for n in [:4] do
    let xs := Oracle.all n
    for h in [:10] do
      for a in [0,1,2,3] do
        let best := min h (n*a)
        let control := score h a (choose n h a) xs
        let ys := (front h a xs).map (·.value)
        let winners := ys.filter (fun p => p.1 == best)
        let peak := (winners.map Prod.snd).min?.getD (control.2+1)
        let any := (ys.map Prod.snd).min?.getD (control.2+1)
        unless winners.length == 1 && ys.all (fun p => best ≤ p.1) &&
            best == control.1 && peak ≤ control.2 && any ≤ peak do
          throw <| IO.userError "attained"
        IO.println s!"{n},{h},{a},{best},{ys.length},{control.2},{peak},{any}"
