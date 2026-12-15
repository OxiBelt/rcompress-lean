import RCompress.Algorithms.Waves.UniformCeiling

open RCompress LZ LZ.Wave

namespace WUniformStudy

def test (d n : Nat) : IO Unit := do
  let menu : List Mode := [⟨3,0⟩,⟨5,1⟩,⟨4,2⟩]
  let h := (List.range d).map UInt8.ofNat
  let out := periodic h d n
  let mut plans := 0
  let mut atRisk := 0
  for cap in [d:d+9] do
    let actual := Shortcut.copy cap d n
    let dist := Shortcut.ceiling cap d
    let model := List.replicate n (Op.back dist)
    let full := allPlans menu actual
    unless full == allPlans menu model do throw <| IO.userError "schedule language"
    if execute h model != some out then atRisk := atRisk+1
    for steps in full do
      unless perform menu h actual steps.reverse == some out &&
          steps.all (fun t => t.lanes ≤ Rebase.Uniform.reach dist t.mode) do
        throw <| IO.userError "permutation"
      plans := plans+1
  IO.println s!"{d},{n},{plans},{atRisk}"

end WUniformStudy

def main : IO Unit := do
  IO.println "distance,length,reversed_plans,incorrect_uniform_replays"
  for d in [1:7] do
    for n in [:6] do WUniformStudy.test d n
