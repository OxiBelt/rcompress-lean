import RCompress.Algorithms.Waves.WaveWindow

open RCompress RCompress.LZ.Wave RCompress.LZ.Wave.Local

namespace WWindowStudy

def run (id : Nat) (menu : List Mode) (n : Nat) : IO Unit := do
  let mut success := 0
  let mut peak := 0
  let mut trials := 0
  for seed in [:5] do
    let xs := (List.range n).map fun i =>
      if (i+seed)%17 == 1 then Op.byte 0 else .back (1+(seed*12+i*seed)%13)
    for rate in [0,1,7] do
      let f : Fee := fun m => rate*(1+m.stages)+m.width%3
      let q := Roll.state menu f xs
      let a := plan menu f xs
      unless q.2.result == a.map DP.Path.cost && q.2.slots.slots.size == widest menu do
        throw <| IO.userError "ring"
      if n ≤ 4 then
        unless q.2.result == (oracle menu f xs).map (bill f) do throw <| IO.userError "exact"
      if let some price := q.2.result then
        success := success+1
        peak := max peak price
      trials := trials+1
  IO.println s!"{id},{n},{widest menu},{menu.length},{trials},{success},{peak}"

end WWindowStudy

def main : IO Unit := do
  IO.println "menu,length,price_slots,modes,cases,solved,max_cost"
  let modes := [[],[Mode.mk 0 0],[Mode.mk 1 0],[Mode.mk 5 0,⟨7,1⟩,⟨3,3⟩],
    Profile.menu 3,Profile.menu 5]
  for (ms,i) in modes.zipIdx do
    for n in [0,1,2,3,4,7,8,9,31,32,33,63,127,253,1024,4096] do
      WWindowStudy.run i ms n
