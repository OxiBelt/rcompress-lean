import RCompress.Algorithms.Waves.DelayMenu

open RCompress LZ LZ.Wave Rebase

namespace WMenuStudy

def test (id : Nat) (ts : List Token) (b : Nat) : IO Unit := do
  let menu : List Mode := [⟨3,0⟩,⟨7,0⟩,⟨5,1⟩]
  let f : Fee := fun m => 10-m.width+m.stages
  let clipped := Delay.options b menu
  let fee := Delay.fee b menu f
  let h : Bytes := [3,4,5,6,7]
  let some out := decode ⟨32,1,258⟩ h ts | throw <| IO.userError "input"
  let mut checked := 0
  let mut orig := 0
  let mut transformed := 0
  let mut wrong := 0
  for c in [required ts:7] do
    let xs := Shortcut.program c ts
    let plans := (allPlans menu xs).filter (fun zs => decide (Buffer.lag zs ≤ b))
    let expected := (plans.map (bill f)).min?
    let some path := Local.plan clipped fee xs | throw <| IO.userError "path"
    let restore := Delay.mapTasks (Delay.original b menu f) path.tasks
    unless expected == some path.cost && bill f restore == path.cost &&
        Buffer.lag restore ≤ b && perform menu h xs restore == some out do
      throw <| IO.userError "restore"
    if Local.Skip.estimate clipped f xs != expected then wrong := wrong+1
    let variants := allPlans clipped xs
    for tasks in variants do
      let physical := Delay.mapTasks (Delay.original b menu f) tasks
      unless Buffer.lag physical ≤ b && bill f physical == bill fee tasks &&
          perform menu h xs physical == some out do throw <| IO.userError "map"
    orig := orig+plans.length
    transformed := transformed+variants.length
    checked := checked+1
  IO.println s!"{id},{b},{checked},{orig},{transformed},{wrong}"

end WMenuStudy

def main : IO Unit := do
  IO.println "case,lag,queries,physical_plans,narrowed_plans,naive_misses"
  let data : List (List Token) :=
    [[],[.lit 4],[.copy 1 5],[.lit 3,.copy 1 4],[.copy 2 2,.copy 3 3]]
  for (ts,id) in data.zipIdx do
    for b in [:8] do WMenuStudy.test id ts b
