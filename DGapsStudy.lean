import RCompress.Formats.Deflate.DGapsModel

open RCompress Deflate Deflate.Describe Deflate.Describe.Pulse.JointKey.Zero

namespace DGapsStudy

def trial (n : Nat) : IO Unit := do
  let xs := sample n
  let mut keys : Std.HashMap (List Nat) (List Nat) := {}
  let mut raw : Std.HashSet (List Nat) := {}
  let mut cells := 0
  let mut positive := 0
  for ys in xs do
    let sorted := ys.mergeSort (fun x y => decide (x ≤ y))
    let ysTail := tall ys
    let key := coords ys
    let p := ysTail.length
    let fee := ((weights p).zipWith (· * ·) key).sum + 18*p
    unless key.length == p+17 && p ≤ 17 && fee == ys.sum && fee ≤ 318 &&
        expand 18 (key.take p) == ysTail do throw <| IO.userError "charge"
    if let some before := keys[key]? then
      unless before == sorted do throw <| IO.userError "order"
    raw := raw.insert sorted
    keys := keys.insert key sorted
    cells := max cells key.length
    positive := max positive (key.filter (· != 0)).length
  unless keys.size == raw.size do throw <| IO.userError "cardinality"
  IO.println s!"{n},{xs.length},{raw.size},{cells},{positive}"

end DGapsStudy

def main : IO Unit := do
  IO.println "runs,inputs,multisets,max_cells,max_nonzero"
  for n in [0,1,2,3,4,5,17] do DGapsStudy.trial n
