import RCompress.Algorithms.Waves.DirectPolicy

open RCompress LZ LZ.Wave Direct Rebase

namespace DPolicyStudy

def test (w id : Nat) (ts : List Token) : IO Unit := do
  let menu := [mode w]
  let f : Fee := fun _ => 1
  let mut all := 0
  let mut possible := 0
  let mut probes := 0
  let mut tokens := 0
  let mut work := 0
  let mut full := 0
  for high in [0,1,3,5,7,16,32,64] do
    let prices := (Rebase.all high ts).flatMap fun xs =>
      (allPlans menu xs).map fun steps => (demand xs,steps.length)
    full := full+prices.length
    for budget in [:8] do
      let expected := ((prices.filter (fun x => x.2 ≤ budget)).map Prod.fst).min?
      let x := Period.query ts w budget high
      unless x.1 == expected && x == Policy.query ts menu f budget high &&
          x.2 ≤ w.log2+1 do throw <| IO.userError "query"
      all := all+1
      if x.1.isSome then possible := possible+1
      probes := probes+x.2
      tokens := tokens+ts.length*x.2
      work := work+(ts.map Token.size).sum*x.2
  IO.println s!"{w},{id},{all},{possible},{probes},{tokens},{work},{full}"

end DPolicyStudy

def main : IO Unit := do
  IO.println "width,case,queries,feasible,probes,token_transfers,reference_positions,pairs"
  let data : List (List Token) := [[],[.lit 1],[.copy 1 5],[.lit 3,.copy 2 4],
    [.copy 1 2,.copy 3 3],[.copy 4 3,.copy 1 3]]
  for w in [1,2,3,4,5,7,8,16] do
    for (ts,id) in data.zipIdx do DPolicyStudy.test w id ts
