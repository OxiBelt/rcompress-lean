import RCompress.Algorithms.Waves.RebaseOptimum

open RCompress RCompress.LZ LZ.Wave

namespace WOptStudy

def rival (seed cap : Nat) : Token → List Op
  | .lit b => [.byte b]
  | .copy d n => (List.range n).map fun i =>
      let choices := Rebase.choices cap d i
      let pick := (3*i*i+13*i+seed*7+seed*i)%choices.length
      choices[pick]?.getD (.back 0)

def test (r kind : Nat) : IO Unit := do
  let menu := Profile.menu r
  let fee : Fee := fun m => 3+2*m.stages
  let h := (List.range 16).map UInt8.ofNat
  let tokens : List Token := [.copy (kind+1) 22,.lit 19,.copy (5-kind) 17,.copy 1 13]
  let some out := decode ⟨64,3,258⟩ h tokens | throw <| IO.userError "tokens"
  let mut checked := 0
  let mut strict := 0
  let mut earlier := 0
  let mut total := 0
  for cap in [Rebase.required tokens,6,8,11,16,21,25] do
    let xs := Shortcut.program cap tokens
    let some best := Local.plan menu fee xs | throw <| IO.userError "plan"
    let front := Local.frontier Profile.total menu xs
    for seed in [:12] do
      let ys := tokens.flatMap (rival seed cap)
      let some path := Local.plan menu fee ys | throw <| IO.userError "rival"
      unless Rebase.demand ys ≤ cap && execute h ys == some out && path.cost ≥ best.cost do
        throw <| IO.userError "value"
      if best.cost < path.cost then strict := strict+1
      for plan in Local.frontier Profile.total menu ys do
        unless perform menu h xs plan.tasks == some out &&
            front.any (fun w => Profile.total.test w.price plan.price) do
          throw <| IO.userError "schedule"
        checked := checked+1
      for m in menu do
        for i in [1:xs.length+1] do
          let a := earliest xs m i
          let b := earliest ys m i
          if a > b then throw <| IO.userError "boundary"
          if a < b then earlier := earlier+1
          total := total+1
  IO.println s!"{2^r},{kind},{checked},{strict},{earlier},{total}"

end WOptStudy

def main : IO Unit := do
  IO.println "width,pattern,frontier_plans,strict_prices,earlier_boundaries,all_boundaries"
  for r in [1:5] do
    for k in [:5] do WOptStudy.test r k
