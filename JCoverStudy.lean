import RCompress.Algorithms.Waves.ProbeCoverage

open RCompress.LZ.Wave.Joint.Probe Oracle

def extra {n : Nat} (xs : List (Key n)) (t : Tree n) :=
  Tree.collect xs (fun _ => t)

def main : IO Unit := do
  IO.println "n,base,added,strategies,perfect,smaller"
  for n in [:4] do
    let probes := keys n
    let ts := library n
    let states := Oracle.all n
    for (t,id) in [Tree.inspect n,Tree.priceFirst n].zipIdx do
      for j in [:n+3] do
        let target := extra ((probes++probes).take j) t
        let candidates := ts.filter fun u => states.all fun x =>
          (u.path x).all (target.path x).contains
        let same := candidates.countP fun u => states.all fun x =>
          (target.path x).all (u.path x).contains
        unless !candidates.isEmpty do throw <| IO.userError "coverage"
        IO.println s!"{n},{id},{j},{candidates.length},{same},{candidates.length-same}"
