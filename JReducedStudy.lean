import RCompress.Algorithms.Waves.ProbeReduced

open RCompress.LZ.Wave.Joint.Probe

def main : IO Unit := do
  IO.println "n,workload,header,fee,trees,forms,tests_full,tests_reduced,points"
  for n in [:4] do
    let xs := Oracle.all n
    let sets := [xs,xs++List.replicate 13 (blank n),xs++List.replicate 15 (lone none),
      xs.filter (fun x => !x none),xs.filter (fun x => x none),[],xs.take (n+2)]
    for (data,id) in sets.zipIdx do
      for (h,a) in [(0,0),(1,1),(4,1),(7,1),(4,3)] do
        let left := Oracle.table h a data
        let right := Normal.values h a data
        let pref := Oracle.order n
        let old := (pref.prune left).map (·.value)
        let new := (pref.prune right).map (·.value)
        unless old.length == new.length && old.all new.contains &&
            pref.cost right + right.length ≤ right.length*right.length do
          throw <| IO.userError "equality"
        IO.println s!"{n},{id},{h},{a},{left.length},{right.length},{pref.cost left},{pref.cost right},{old.length}"
