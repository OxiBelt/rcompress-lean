import RCompress.Algorithms.Waves.ProbeRemainder

open RCompress.LZ.Wave.Joint.Probe Normal

def main : IO Unit := do
  IO.println "n,states,prefixes,groups,retained"
  for n in [:7] do
    let xs := (Oracle.all n).filter relevant ++ [blank n,blank n]
    let mut groups := 0
    let mut retained := 0
    for qs in orders n do
      let mut now := xs
      for i in [:n+1] do
        let rem := qs.drop i
        let assigned := DP.pending xs rem
        unless assigned.length == now.length && (assigned.map (fun x => (Oracle.keys n).map x)) ==
            now.map (fun x => (Oracle.keys n).map x) do throw <| IO.userError "remainders"
        retained := retained+now.length
        groups := groups+1
        if let some key := qs[i]? then now := miss key now
    IO.println s!"{n},{xs.length},{n+1},{groups},{retained}"
