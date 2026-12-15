import RCompress.Formats.Deflate.DInfoModel

open RCompress Deflate Deflate.Describe Deflate.Describe.Pulse

namespace DInfoStudy
open Box

def test (n : Nat) : IO Unit := do
  let labels := Box.count 3 (by decide)
  let mut seen : Std.HashMap (List Nat) Nat := {}
  let mut biggest := 0
  for i in [:labels.count] do
    let x := labels.unrank i
    let v := Box.row x
    unless collect (input x) == v do throw <| IO.userError "generator"
    let key := history Box.menu v n
    let value := 1+seen.getD key 0
    seen := seen.insert key value
    biggest := max biggest value
  unless n != 7 || seen.size == labels.count do throw <| IO.userError "observability"
  IO.println s!"{n},{labels.count},{seen.size},{biggest}"

end DInfoStudy

def main : IO Unit := do
  IO.println "depth,inputs,classes,max_collision"
  for d in [:8] do DInfoStudy.test d
