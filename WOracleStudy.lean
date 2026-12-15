import RCompress.Algorithms.Waves.WaveOracle

open RCompress RCompress.LZ LZ.Wave
namespace WOracleStudy

def inputs : Nat → List (List Op)
  | 0 => [[]]
  | n+1 =>
    let shorter := inputs n
    [Op.byte 65,.back 1,.back 3].flatMap fun a => shorter.map (a::·)

def modes : List (List Mode) :=
  [[],[⟨0,1⟩],[⟨4,0⟩],[⟨2,0⟩,⟨4,1⟩,⟨5,3⟩]]

def run (id : Nat) (menu : List Mode) (n : Nat) : IO Unit := do
  let mut tried := 0
  let mut count := 0
  let mut solvable := 0
  let mut aggregate := 0
  let mut mixed := 0
  let mut ties := 0
  let fee : Fee := fun m => 2+m.stages
  for xs in inputs n do
    let h : Bytes := [11,22,33]
    let some v := execute h xs | throw <| IO.userError "input"
    let plans := allPlans menu xs
    let choice := oracle menu fee xs
    tried := tried+1
    count := count+plans.length
    unless choice.isSome == !plans.isEmpty do throw <| IO.userError "coverage"
    let some plan := choice | continue
    solvable := solvable+1
    let best := bill fee plan
    aggregate := aggregate+best
    let mut equal := 0
    for a in plans do
      unless perform menu h xs a == some v && best ≤ bill fee a do
        throw <| IO.userError "partition"
      if bill fee a == best then equal := equal+1
    unless equal > 0 do throw <| IO.userError "minimum"
    if equal > 1 then ties := ties+1
    if (plan.map Task.mode).eraseDups.length > 1 then mixed := mixed+1
  IO.println s!"{id},{n},{tried},{count},{solvable},{aggregate},{mixed},{ties}"

end WOracleStudy

def main : IO Unit := do
  IO.println "menu,bytes,inputs,schedules,solved,sum_price,mixed_choices,nonunique"
  for (menu,i) in WOracleStudy.modes.zipIdx do
    for n in [:6] do WOracleStudy.run i menu n
