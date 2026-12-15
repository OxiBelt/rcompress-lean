import RCompress.Algorithms.Waves.WaveFrontier

open RCompress RCompress.LZ LZ.Wave

namespace WFrontStudy

def metric (peak : Bool) : Metric (Nat × Nat) where
  start := (0,0)
  step x m := (x.1+1,if peak then max x.2 m.stages else x.2+m.stages)
  le a b := a.1 ≤ b.1 ∧ a.2 ≤ b.2
  decideLe := fun _ _ => inferInstance
  refl _ := ⟨Nat.le_refl _,Nat.le_refl _⟩
  trans := by intro a b c l r;omega
  equal := by intro a b l r;exact Prod.ext (by omega) (by omega)
  monotone := by intro a b h m;dsimp only;split <;> omega
  grows := by intro a m;dsimp only;split <;> omega

def inputs : Nat → List (List Op)
  | 0 => [[]]
  | n+1 =>
    let old := inputs n
    [Op.byte 0,.back 1,.back 3].flatMap fun a => old.map (a::·)

def test (n : Nat) (peak : Bool) : IO Unit := do
  let g := metric peak
  let menu : List Mode := [⟨4,0⟩,⟨4,1⟩,⟨4,2⟩]
  let mut points := 0
  let mut multi := 0
  let mut largest := 0
  let mut evaluated := 0
  let mut cases := 0
  for xs in inputs n do
    let h : Bytes := [11,12,31]
    let out := execute h xs
    let rows := g.solve menu xs
    let costs := rows.map Label.price
    let all := allPlans menu xs
    let possible := (all.map g.score).eraseDups
    let front := possible.filter (fun x => !possible.any (fun y => y != x && g.test y x))
    unless costs.length == front.length && costs.all front.contains && front.all costs.contains do
      throw <| IO.userError "frontier"
    for z in rows do
      unless g.score z.tasks == z.price && perform menu h xs z.tasks == out do
        throw <| IO.userError "trace"
    points := points+costs.length
    largest := max largest costs.length
    if costs.length > 1 then multi := multi+1
    evaluated := evaluated+all.length
    cases := cases+1
  IO.println s!"{peak},{n},{cases},{evaluated},{points},{multi},{largest}"

end WFrontStudy

def main : IO Unit := do
  IO.println "peak_instead_of_sum,bytes,inputs,all_plans,nondominated,multiple,maximum"
  for peak in [true,false] do
    for n in [:6] do WFrontStudy.test n peak
