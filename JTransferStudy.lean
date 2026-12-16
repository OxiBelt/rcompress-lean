import RCompress.Algorithms.Waves.ProbeTransfer

open RCompress.LZ.Wave.Joint.Probe Normal

def main : IO Unit := do
  IO.println "n,workload,states,choices,failed_sum,rank_sum"
  for n in [1:7] do
    let xs := Oracle.all n
    for (v,id) in [xs,xs.filter relevant,[blank n],[lone none],[],xs.filter (fun x => !quiet x)].zipIdx do
      let mut skipped := 0
      let mut total := 0
      for j in edges n do
        let part := miss j v
        skipped := skipped+part.length
        let tail := (edges n).erase j
        let got := Normal.next v.length (profile part tail)
        unless got == profile v (j::tail) do throw <| IO.userError "transfer"
        total := total+got.2
      IO.println s!"{n},{id},{v.length},{n},{skipped},{total}"
