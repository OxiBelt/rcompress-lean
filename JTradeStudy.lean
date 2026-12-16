import RCompress.Algorithms.Waves.DirectOracle
import RCompress.Algorithms.Waves.ProbeTrade

open RCompress.LZ.Wave.Joint.Probe Oracle

def main : IO Unit := do
  IO.println "edges,workload,header,fee,candidates,points,peak,total"
  for n in [:4] do
    let xs := Oracle.all n
    let data := [xs,(xs.filter (fun x => x none)) ++ xs,xs.filter (fun x => !x none),
      xs ++ List.replicate 50 (blank n),xs ++ List.replicate 50 (lone none)]
    for (v,id) in data.zipIdx do
      for (h,a) in [(1,1),(3,1),(4,1),(7,1),(4,3)] do
        let zs := table h a v
        let wanted := RCompress.LZ.Wave.Joint.Oracle.pareto (zs.map (·.value))
        let ps := (front h a v).map (·.value)
        unless !ps.isEmpty && ps.length == wanted.length && wanted.all ps.contains do
          throw <| IO.userError "trade"
        for p in ps do
          IO.println s!"{n},{id},{h},{a},{zs.length},{ps.length},{p.1},{p.2}"
