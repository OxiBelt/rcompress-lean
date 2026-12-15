import RCompress.Algorithms.Waves.HistorySweep

open RCompress LZ LZ.Wave Rebase.History

namespace WSweepStudy

/-- Release after serial preparation, then ordered issue on a
    distinct resource. A change of order can change the finish. -/
def pipe : Metric Profile.Price where
  start := (0,0)
  step x m := (x.1+1+m.stages,max x.2 (x.1+1+m.stages)+m.width)
  le a b := a.1 ≤ b.1 ∧ a.2 ≤ b.2
  decideLe := fun _ _ => inferInstance
  refl _ := ⟨Nat.le_refl _,Nat.le_refl _⟩
  trans := by intros;omega
  equal := by intros;apply Prod.ext <;> omega
  monotone := by intros;dsimp only;omega
  grows := by intros;dsimp only;omega

abbrev Price := Nat × Profile.Price

def dominates (g : Metric Profile.Price) (a b : Price) :=
  decide (a.1 ≤ b.1) && g.test a.2 b.2

def test (id : Nat) (ts : List Token) (hi : Nat) : IO Unit := do
  let menu : List Mode := [⟨2,0⟩,⟨4,1⟩]
  let h := [1,3,7,9].map UInt8.ofNat
  let some out := decode ⟨8,1,258⟩ h ts | throw <| IO.userError "invalid input"
  let mut pairs := 0
  let mut points := 0
  let mut touched := 0
  let options := Rebase.all hi ts
  for g in [Profile.total,Profile.depth,pipe] do
    let mut prices : List Price := []
    for xs in options do
      let actual := Rebase.demand xs
      for tasks in allPlans menu xs do
        let cost := (actual,g.score tasks)
        if !prices.contains cost then prices := cost :: prices
        pairs := pairs+1
    let exact := prices.filter (fun x => !prices.any fun y => y != x && dominates g y x)
    let got := frontier g ts menu hi
    let found := got.map Label.price
    unless found.length == exact.length && exact.all found.contains do
      throw <| IO.userError "membership"
    for x in got do
      unless replay ts menu h x == some out && g.score x.tasks == x.price.2 &&
          Rebase.demand (Shortcut.program x.price.1 ts) == x.price.1 do
        throw <| IO.userError "realization"
    touched := touched+prices.length
    points := points+got.length
  IO.println s!"{id},{hi},{options.length},{pairs},{touched},{points}"

end WSweepStudy

def main : IO Unit := do
  IO.println "case,ceiling,programs,scored_plans,different_prices,frontier"
  let data : List (List Token) :=
    [[],[.lit 66],[.copy 1 5],[.copy 1 2,.copy 2 3],[.lit 3,.copy 1 3,.copy 4 1],
     [.copy 3 2,.copy 1 3,.lit 0],[.copy 1 3,.copy 1 3],[.copy 2 3,.lit 9,.copy 1 2]]
  for (ts,id) in data.zipIdx do
    for hi in [:7] do WSweepStudy.test id ts hi
