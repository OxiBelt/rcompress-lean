import RCompress.Formats.Container.PeakPlacement

open RCompress RCompress.Container Placement Trade

namespace MRoleStudy

def run (s : Brotli.Standard) (n index len : Nat) : IO Unit := do
  let ps := (List.range n).map fun i => Store.piece (List.replicate (if i == index then len else 0) 42)
  let whole := Joint.oracle ps
  let z := efficient whole
  let small := plan ps
  let reduced := efficient (small.map (Joint.reprice ps))
  unless z == Sweep.frontier whole do throw <| IO.userError "joint"
  let mut lost := 0
  let mut extra := 0
  let mut best := 100000
  let mut approx := 100000
  for a in whole do
    let gap := Batch.gap ps a.query
    let wire := render ps {} a
    let some _ := extract {} s 4096 wire | throw <| IO.userError "resource"
    unless Joint.observe {} gap == some a.cost &&
        Stream.Pressure.cost {} s 4096 Stream.full wire == a.cost.queue do
      throw <| IO.userError "measurement"
    if z.contains a then
      best := min best a.cost.queue
      unless reduced.contains a do lost := lost+1
    if reduced.contains a then
      approx := min approx a.cost.queue
      unless z.contains a do extra := extra+1
  IO.println s!"{n},{index},{len},{small.length},{z.length},{reduced.length},{lost},{extra},{best},{approx}"

end MRoleStudy

def main : IO Unit := do
  let some std := Brotli.standard | throw <| IO.userError "tables"
  IO.println "rows,large_at,len,queue_plan,joint_plan,reprice_plan,lost,spurious,min_peak,restricted_peak"
  for n in [2,3,4,5,8,13] do
    for i in [:n] do
      for len in [0,6,41,125,251] do MRoleStudy.run std n i len
