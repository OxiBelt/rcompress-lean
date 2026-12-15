import RCompress.Algorithms.Waves.PeriodicOrder

open RCompress RCompress.LZ LZ.Wave

namespace WMonStudy

def test (r seed : Nat) : IO Unit := do
  let ts : List Token := [.lit 1,.copy (seed%11+1) 24,.copy ((seed+5)%13+1) 18,
    .lit 2,.copy 3 (9+seed)]
  let menu := Profile.menu r
  let g := Profile.total
  let fee : Fee := fun m => 2+m.stages
  let mut previous := 100000
  let mut original := 0
  let mut checked := 0
  let mut gains := 0
  let mut first := 0
  let mut old := []
  let mut prev : List RCompress.LZ.Wave.Task := []
  let h := (List.range 16).map UInt8.ofNat
  let some out := decode ⟨64,3,258⟩ h ts | throw <| IO.userError "tokens"
  for cap in [:2*2^r+2] do
    let xs := Shortcut.program cap ts
    let some p := Local.plan menu fee xs | throw <| IO.userError "schedule"
    let front := Local.frontier g menu xs
    if cap == 0 then original := p.cost
    else
      unless p.cost ≤ previous && perform menu h xs prev == some out do
        throw <| IO.userError "monotonicity"
      if p.cost < previous then
        gains := gains+1
        first := cap
      for x in old do
        unless front.any (fun y => g.test y.price x) do throw <| IO.userError "Pareto"
        checked := checked+1
    previous := p.cost
    old := front.map Label.price
    prev := p.tasks
  IO.println s!"{2^r},{seed},{checked},{gains},{first},{original},{previous}"

end WMonStudy

def main : IO Unit := do
  IO.println "width,seed,prior_prices,strict_changes,first_best,initial,final"
  for r in [1:5] do
    for seed in [:12] do WMonStudy.test r seed
