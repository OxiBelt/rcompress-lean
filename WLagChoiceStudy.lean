import RCompress.Algorithms.Waves.DelaySearch

open RCompress LZ LZ.Wave Rebase

namespace WLagChoiceStudy

def test (id : Nat) (ts : List Token) : IO Unit := do
  let menu : List Mode := [⟨3,0⟩,⟨7,0⟩,⟨4,1⟩]
  let f : Fee := fun m => 10-m.width+2*m.stages
  let h := (List.range 8).map UInt8.ofNat
  let some expected := decode ⟨64,1,258⟩ h ts | throw <| IO.userError "invalid"
  let mut pool : List (Nat × Nat × Nat) := []
  let mut plans := 0
  for xs in Rebase.all 6 ts do
    let d := demand xs
    for tasks in allPlans menu xs do
      let tag := (d,bill f tasks,Buffer.lag tasks)
      if !pool.contains tag then pool := tag :: pool
      plans := plans+1
  for lag in [:6] do
    let mut queries := 0
    let mut success := 0
    let mut charges := 0
    let mut probes := 0
    for top in [:7] do
      for budget in [0,3,5,6,8,9,10,11,12,14,15,20,30] do
        let ok := pool.filter (fun x => decide (x.1 ≤ top ∧ x.2.1 ≤ budget ∧ x.2.2 ≤ lag))
        let result := Delay.choose lag ts menu f budget top
        let narrow := Delay.options lag menu
        let used := (Folded.query ts narrow (Delay.fee lag menu f) budget top).2
        unless used ≤ (lag+1).log2+1 do throw <| IO.userError "probes"
        queries := queries+1
        probes := probes+used
        match result with
        | none => unless ok.isEmpty do throw <| IO.userError "missing"
        | some x =>
          unless ok.contains (x.history,x.price,Buffer.lag x.tasks) &&
              ok.all (fun y => x.history < y.1 || (x.history == y.1 && x.price ≤ y.2.1)) &&
              x.run menu h ts == some expected do throw <| IO.userError "minimum"
          success := success+1
          charges := charges+x.price
    IO.println s!"{id},{lag},{plans},{pool.length},{queries},{success},{charges},{probes}"

end WLagChoiceStudy

def main : IO Unit := do
  IO.println "case,lag,oracle_pairs,oracle_triples,queries,viable,total_fees,probes"
  let data : List (List Token) :=
    [[],[.lit 1],[.copy 1 5],[.lit 2,.copy 1 4],[.copy 2 3,.copy 3 2],
      [.copy 1 2,.lit 6,.copy 1 2]]
  for (ts,id) in data.zipIdx do WLagChoiceStudy.test id ts
