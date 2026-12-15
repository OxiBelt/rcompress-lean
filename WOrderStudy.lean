import RCompress.Algorithms.Waves.WaveOrder

open RCompress RCompress.LZ LZ.Wave

namespace WOrderStudy

def price : Metric (Nat × Nat) where
  start := (0,0)
  step a m := (a.1+1+m.stages,max a.2 m.width)
  le a b := a.1 ≤ b.1 ∧ a.2 ≤ b.2
  decideLe := fun _ _ => inferInstance
  refl _ := ⟨Nat.le_refl _,Nat.le_refl _⟩
  trans := by intro a b c l r;omega
  equal := by intro a b l r;exact Prod.ext (by omega) (by omega)
  monotone := by intro a b h m;dsimp only;omega
  grows := by intro a m;dsimp only;omega

def row (n mode : Nat) : IO Unit := do
  let locations := (List.range n).map fun i =>
    let x := match mode with
      | 0 => (i,n-i)
      | 1 => (i%5,(3*i+1)%7)
      | 2 => (n-i,n-i)
      | _ => (1,1)
    Label.mk x ([] : List RCompress.LZ.Wave.Task)
  let front := price.prune locations
  let costs := (front.map Label.price)
  let expected := locations.filter fun y =>
    !locations.any fun z => z.price != y.price && price.test z.price y.price
  let all := expected.map Label.price
  unless costs.all all.contains && all.all costs.contains &&
      costs.eraseDups.length == costs.length &&
      locations.all (fun x => front.any (fun y => price.test y.price x.price)) do
    throw <| IO.userError "antichain"
  IO.println s!"{mode},{n},{all.length},{costs.length}"

end WOrderStudy

def main : IO Unit := do
  IO.println "pattern,labels,all_ties,distinct"
  for mode in [:4] do
    for n in [0,1,2,8,16,64,127,256] do WOrderStudy.row n mode
