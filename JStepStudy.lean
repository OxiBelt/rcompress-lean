import RCompress.Algorithms.Waves.DirectOracle
import RCompress.Algorithms.Waves.ProbeRankStep

open RCompress.LZ.Wave.Joint.Probe Normal

def main : IO Unit := do
  IO.println "n,workload,parents,children,candidates,points"
  for n in [1:7] do
    let states := Oracle.all n
    let sets := [states.filter relevant,(List.range 53).map (fun i => bits n (i*i+i+7)),[]]
    for (xs,id) in sets.zipIdx do
      let rem := edges n
      let children (i : Key n) :=
        let us := enumerate (n-1) (rem.erase i)
        (DP.compare n).prune (us.map fun p => DP.Entry.mk p (profile (miss i xs) p))
      let got := DP.merge xs.length rem children
      let expected := RCompress.LZ.Wave.Joint.Oracle.pareto ((orders n).map (profile xs))
      let scores := got.map (·.value)
      unless scores.length == expected.length && expected.all scores.contains &&
          got.all (fun z => profile xs z.order == z.value) do
        throw <| IO.userError "prepending"
      let count := (rem.map (fun i => (children i).length)).sum
      IO.println s!"{n},{id},{(orders n).length},{n},{count},{got.length}"
