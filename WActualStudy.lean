import RCompress.Algorithms.Waves.QuotientFrontier

open RCompress LZ LZ.Wave Rebase.Uniform

namespace WActualStudy

def le (x y : Nat × Nat) := decide (x.1 ≤ y.1 ∧ x.2 ≤ y.2)

def test (n d hi : Nat) : IO Unit := do
  let ts : List Token := [.copy d n]
  let options := Rebase.all hi ts
  let h := (List.range d).map UInt8.ofNat
  let output := periodic h d n
  let mut paired := 0
  let mut kept := 0
  let mut probes := 0
  for w in [1,2,3,4,6] do
    for r in [:3] do
      let m : Mode := ⟨w,r⟩
      let mut costs := []
      for xs in options do
        let actual := Rebase.demand xs
        for tasks in allPlans [m] xs do
          let price := (actual,tasks.length)
          if !costs.contains price then costs := price :: costs
          paired := paired+1
      let best := costs.filter fun x => !costs.any (fun y => y != x && le y x)
      let got := frontier m d n hi
      unless got.length == best.length && best.all got.contains do throw <| IO.userError "Pareto"
      for (c,b) in got do
        let xs := Shortcut.copy c d n
        let tasks := batches m (Shortcut.ceiling c d) n
        unless Rebase.demand xs == c && tasks.length == b &&
            perform [m] h xs tasks == some output do throw <| IO.userError "execution"
      kept := kept+got.length
      probes := probes+1
  IO.println s!"{n},{d},{hi},{options.length},{probes},{paired},{kept}"

end WActualStudy

def main : IO Unit := do
  IO.println "length,distance,ceiling,programs,frontiers,program_plans,efficient"
  for n in [1:7] do
    for d in [1:4] do
      for hi in [0,1,2,3,5,6] do WActualStudy.test n d hi
