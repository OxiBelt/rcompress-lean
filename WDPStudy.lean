import RCompress.Algorithms.Waves.WaveRecurrence

open RCompress RCompress.LZ LZ.Wave
namespace WDPStudy

def menu : List Mode := [⟨8,0⟩,⟨8,1⟩,⟨8,2⟩,⟨8,3⟩]

def pricing (id : Nat) : Fee := fun m =>
  match id with
  | 0 => 1
  | 1 => 1+m.stages
  | 2 => 3+2*m.stages
  | 3 => 1+2^m.stages
  | _ => if m.stages == 1 then 0 else 3

def inputs : Nat → List (List Op)
  | 0 => [[]]
  | n+1 =>
    let old := inputs n
    [Op.byte 0,.back 1,.back 3].flatMap fun a => old.map (a::·)

def families (len : Nat) : List (List Op) :=
  (List.range 64).map fun seed =>
    (List.range len).map fun i =>
      let t := (i*257+i*i*seed+seed*47)%31
      if t < 5 then Op.byte (UInt8.ofNat t)
      else if t < 14 then .back 1 else .back ((t+seed)%16+1)

def trial (n id : Nat) (cases : List (List Op)) (small : Bool) : IO Unit := do
  let h := (List.range 16).map UInt8.ofNat
  let f := pricing id
  let mut exact := 0
  let mut alone := 0
  let mut fallback := 0
  let mut strict := 0
  let mut saved := 0
  for xs in cases do
    let some actual := execute h xs | throw <| IO.userError "input"
    let some a := DP.solve menu f xs | throw <| IO.userError "path"
    let pureCosts := menu.filterMap (fun m => (DP.solve [m] f xs).map DP.Path.cost)
    let some standalone := pureCosts.min? | throw <| IO.userError "uniform"
    let uniform := uniformPlan ⟨8,3⟩ n
    unless perform menu h xs a.tasks == some actual && bill f a.tasks == a.cost &&
        a.cost ≤ standalone && standalone ≤ bill f uniform do throw <| IO.userError "minimum"
    if small then
      unless (oracle menu f xs).map (bill f) == some a.cost &&
          (DP.solve [] f xs).isSome == xs.isEmpty do throw <| IO.userError "oracle"
    if a.cost < standalone then strict := strict+1
    saved := max saved (standalone-a.cost)
    exact := exact+a.cost
    alone := alone+standalone
    fallback := fallback+bill f uniform
  IO.println s!"{n},{id},{small},{cases.length},{fallback},{alone},{exact},{strict},{saved}"

end WDPStudy

def main : IO Unit := do
  IO.println "bytes,fee,exhaustive,inputs,worst_mode,best_single,adaptive,strict,largest_gain"
  for id in [:5] do
    for n in [:6] do WDPStudy.trial n id (WDPStudy.inputs n) true
    for n in [13,32,65] do WDPStudy.trial n id (WDPStudy.families n) false
