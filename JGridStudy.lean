import RCompress.Algorithms.Waves.ProbeExecution

open RCompress.LZ.Wave.Joint.Probe Normal

def main : IO Unit := do
  IO.println "n,case,header,fee,raw_ranks,candidates,points"
  for n in [:11] do
    let data := [(List.range 79).map (fun i => bits n (i*31+7)),
      List.replicate 10 (bits n 5) ++ List.replicate 10 (bits n 6) ++ [bits n 1,bits n 2],
      [blank n],[]]
    for (xs,id) in data.zipIdx do
      let zs := DP.fast (xs.filter relevant)
      for (h,a) in [(0,0),(1,1),(4,1),(12,3),(32,1)] do
        let offers := DP.candidatesFor h a xs zs
        let found := (Oracle.order n).prune offers
        unless offers.length ≤ n+2 && !found.isEmpty && offers.all
            (fun z => Oracle.score h a z.tree xs == z.value) do
          throw <| IO.userError "prices"
        if n ≤ 5 then
          let ref := (front h a xs).map (·.value)
          unless found.length == ref.length && found.all (fun z => ref.contains z.value)
            do throw <| IO.userError "frontier"
        IO.println s!"{n},{id},{h},{a},{zs.length},{offers.length},{found.length}"
