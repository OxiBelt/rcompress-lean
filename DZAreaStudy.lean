import RCompress.Experiments.SharpColumn
import RCompress.Algorithms.CurveVector

open RCompress Deflate Deflate.Describe Deflate.Describe.Number.Cache

namespace DZAreaStudy

def header (m : Dynamic.Metadata) : IO Unit := do
  let some enc := Finite.describe .complete Sharp.books m.fields | throw <| IO.userError "tree"
  let some (back,[]) := Dynamic.readHeader .complete enc.bits | throw <| IO.userError "read"
  unless back.literals == Sharp.ll && back.distances == Sharp.dd do throw <| IO.userError "table"

def examine (name : String) (bs : List Batch) : IO Unit := do
  let zeros := Joint.group bs 0
  let mut missing := 0
  let mut only := 0
  let mut peak := 0
  let mut distinct : Std.HashSet (List Nat) := {}
  for (r,s,d) in triples do
    let pairs := summaries bs r s d
    let f := fun l => evaluate l pairs
    let report := summarize f
    for j in [:8] do
      unless report.atPrice j == f j do throw <| IO.userError "loss"
    if let some u := report.live then
      let slopes := u.slope::u.tail
      let sorted := slopes.mergeSort (· ≥ ·)
      unless u.slope ≤ 26 && 8*u.slope ≤ u.start && u.start+69*u.slope ≤ 2226 &&
          slopes == sorted do throw <| IO.userError "slope"
      if report.disabled.isNone then only := only+1
      distinct := distinct.insert slopes
      peak := max peak u.slope
    else missing := missing+1
  IO.println s!"{name},{Finite.All.weight zeros},{zeros.length},{missing},{only},{distinct.size},{peak}"

end DZAreaStudy

def main : IO Unit := do
  DZAreaStudy.header Sharp.first
  DZAreaStudy.header Sharp.next
  IO.println "name,zero_positions,zero_runs,impossible,requires_long,slopes,maximum"
  DZAreaStudy.examine "attained" (batches (Joint.input Sharp.books))
  DZAreaStudy.examine "one" (batches (Joint.input witness))
  for m in [1,2,3,5,9,11,12,15,17,21,26] do
    let n := 318/m-1
    let xs := (List.replicate m (List.replicate n 0 ++ [1])).flatten
    DZAreaStudy.examine s!"gaps{m}" (batches xs)
