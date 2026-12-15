import RCompress.Algorithms.Waves.ModeScan
import RCompress.Algorithms.Waves.RebaseOracle

open RCompress RCompress.LZ LZ.Wave

namespace WListStudy

def covers (a b : Profile.Price) := decide (a.1 ≤ b.1 ∧ a.2 ≤ b.2)

def update (front : List Profile.Price) (p : Profile.Price) :=
  if front.any (covers · p) then front else p :: front.filter (fun q => !covers p q)

def test (label : String) (ts : List Token) (cap : Nat) : IO Unit := do
  let h := [17,18,19,20].map UInt8.ofNat
  let p : Limits := ⟨16,1,258⟩
  let some out := decode p h ts | throw <| IO.userError "invalid"
  let menu : List Mode := [⟨4,0⟩,⟨4,1⟩]
  let fee : Fee := fun m => 4+3*m.stages
  let ys := Rebase.all cap ts
  let xs := Shortcut.program cap ts
  unless ys.isEmpty == decide (cap < Rebase.required ts) do throw <| IO.userError "existence"
  let mut count := 0
  let mut optimum := 100000
  let mut front := []
  for rival in ys do
    unless execute h rival == some out && Rebase.demand rival ≤ cap do
      throw <| IO.userError "lane oracle"
    for tasks in allPlans menu rival do
      unless perform menu h xs tasks == some out do throw <| IO.userError "transfer"
      let price := (tasks.length,(tasks.map (·.mode.stages)).sum)
      count := count+1
      optimum := min optimum (bill fee tasks)
      front := update front price
  let mut plans := 0
  if !ys.isEmpty then
    unless ys.any (· == xs) do throw <| IO.userError "representative"
    plans := (allPlans menu xs).length
    let actual := (Local.frontier Profile.total menu xs).map Label.price
    unless actual.length == front.length && front.all actual.contains &&
        Local.Skip.estimate menu fee xs == some optimum do throw <| IO.userError "scheduling"
  let score := if ys.isEmpty then "-" else toString optimum
  IO.println s!"{label},{cap},{ys.length},{count},{plans},{front.length},{score}"

end WListStudy

def main : IO Unit := do
  IO.println "case,cap,programs,program_plans,representative_plans,efficient_prices,fee"
  let inputs : List (String × List Token) :=
    [("empty",[]),("literal",[.lit 0]),("period2",[.copy 2 6]),("two",[.copy 1 3,.copy 1 3]),
     ("mixed",[.lit 1,.copy 1 2,.copy 3 3]),("lag",[.copy 1 2,.lit 33,.copy 2 3])]
  for (name,ts) in inputs do
    for cap in [:7] do WListStudy.test name ts cap
  for n in [1:7] do
    for cap in [:n+1] do WListStudy.test s!"unit{n}" [.copy 1 n] cap
