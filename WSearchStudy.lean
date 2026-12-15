import RCompress.Algorithms.Waves.BudgetSearch

open RCompress RCompress.LZ LZ.Wave

namespace WSearchStudy

def check (label : String) (ts : List Token) (menu : List Mode) (rate : Nat) : IO Unit := do
  let lo := Rebase.required ts
  let top := 12
  let fee : Fee := fun m => rate+3*m.stages
  let prices := (List.range (top+1)).map fun c =>
    (Rebase.optimum c ts menu fee).map (bill fee)
  let mut possible := 0
  let mut checks := 0
  let mut peak := 0
  for budget in [:36] do
    let result := Rebase.Search.first (Rebase.affordable ts menu fee budget) lo (top+1)
    let expected := prices.findIdx (fun q => q.any (· ≤ budget))
    unless expected == result.1 && result.2 ≤ 4 do throw <| IO.userError "first"
    if expected ≤ top then possible := possible+1
    checks := checks+result.2
    peak := max peak result.2
  IO.println s!"{label},{menu.length},{rate},{lo},{possible},{checks},{peak}"

def abstractCases : IO Unit := do
  for n in [:257] do
    let mut height := 0
    for cut in [:n+1] do
      let (x,k) := Rebase.Search.first (fun i => 7+cut ≤ i) 7 (7+n)
      unless x == 7+cut do throw <| IO.userError "cut"
      height := max height k
    unless n < 2^height && (height == 0 || 2^(height-1) ≤ n) do
      throw <| IO.userError "height"

end WSearchStudy

def main : IO Unit := do
  WSearchStudy.abstractCases
  IO.println "case,modes,base_fee,mandatory,possible_36,probes,max_probes"
  let inputs : List (String × List Token) :=
    [("empty",[]),("constant",[.copy 1 5]),("period2",[.copy 2 5]),
     ("mixed",[.lit 7,.copy 1 3,.copy 2 2]),("independent",[.copy 7 3,.copy 6 3])]
  let modes : List (List Mode) := [[],[⟨0,1⟩],[⟨4,0⟩],[⟨4,0⟩,⟨4,1⟩]]
  for (name,ts) in inputs do
    for menu in modes do
      for rate in [0,4] do WSearchStudy.check name ts menu rate
