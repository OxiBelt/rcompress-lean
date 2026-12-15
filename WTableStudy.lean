import RCompress.Algorithms.Waves.ScheduleTable

open RCompress RCompress.LZ LZ.Wave
namespace WTableStudy

def snapshot (xs : Metric.Table Profile.Price) :=
  xs.map fun row => row.map (fun x => (x.price,x.rev))

def test (ms : List Mode) (id n : Nat) : IO Unit := do
  let mut visited := 0
  let mut complete := 0
  let mut all := 0
  let mut greatest := 0
  for seed in [:12] do
    let xs := (List.range n).map fun i =>
      if i%8 == 0 then Op.byte 3 else .back (1+(i*i+seed*131)%9)
    let h : Bytes := [0,1,3,4,13,17,20,9,12]
    let some out := execute h xs | throw <| IO.userError "input"
    for cost in [0,2,5] do
      let fee : Fee := fun m => if cost == 0 then 0 else 2+cost*m.stages
      let a := Local.weighted ms fee xs
      let b := DP.table ms fee xs xs.length
      unless a == b do throw <| IO.userError "trace"
      if let some p := DP.readAt a n then
        unless perform ms h xs p.tasks == some out do throw <| IO.userError "result"
        complete := complete+1
      visited := visited+a.size
    for g in [Profile.total,Profile.depth] do
      let c := Local.fronts g ms xs
      unless snapshot c == snapshot (g.table ms xs n) do throw <| IO.userError "front"
      for row in c do
        all := all+row.length
        greatest := max greatest row.length
      visited := visited+c.size
  IO.println s!"{id},{n},{ms.length},{Local.widest ms},{visited},{complete},{all},{greatest}"

end WTableStudy

def main : IO Unit := do
  IO.println "menu,length,modes,maximum_width,rows_checked,weighted_solved,pareto_labels,largest_set"
  let modes : List (List Mode) :=
    [[],[⟨0,2⟩],[⟨7,0⟩,⟨4,2⟩,⟨8,3⟩],[⟨2,0⟩,⟨2,0⟩,⟨4,1⟩],Profile.menu 4,Profile.menu 5]
  for (ms,i) in modes.zipIdx do
    for n in [0,1,3,8,13,17,31,32,45] do WTableStudy.test ms i n
