import RCompress.Formats.Container.PlacementWings

open RCompress RCompress.Container Placement Trade

namespace TWingStudy

def run (name : String) (ps : List Piece) : IO Unit := do
  let xs := live ps
  let early := Trade.low xs
  let late := Trade.high xs
  let result := efficient xs
  let work := Sweep.traffic early late
  let k := xs.length
  unless result == Sweep.frontier xs && late.reverse++early == xs &&
      work.heads ≤ 2*(k-1) && work.keys ≤ 5*k do throw <| IO.userError "ordering"
  let costs := result.map Site.cost
  IO.println s!"{name},{ps.length},{k},{early.length},{late.length},{result.length},{costs.eraseDups.length},{work.heads},{work.keys},{k*k}"

end TWingStudy

def main : IO Unit := do
  IO.println "family,pieces,admitted,early,late,efficient,distinct,head_tests,key_slots,all_pairs"
  for (label,ps) in Batch.Gaps.groups do TWingStudy.run label ps
  for n in [64,128,256,512,1024] do
    for gap in [0,2,5] do
      TWingStudy.run s!"spaced-{n}-{gap}" (Batch.Grid.Trials.input n gap)
