import RCompress.Formats.Deflate.DBatchModel

open RCompress Deflate Deflate.Describe Deflate.Describe.Pulse
namespace DBatchStudy
open JointKey

def test (n : Nat) : IO Unit := do
  let rows := sample n
  let mut keys : Std.HashMap Nat (List Nat) := {}
  let mut reference : Std.HashSet (List Nat) := {}
  let mut active := 0
  let mut maxActive := 0
  for xs in rows do
    let bs := batches xs
    let id := JointKey.encode bs
    let cols := coords bs values
    let k := (cols.filter (· != 0)).length
    active := active+k
    maxActive := max maxActive k
    let direct := values.map fun w => (stats bs w).narrow
    unless id < 2^172 && cols.length == 105 && JointKey.decode id == cols &&
        (stats bs 0).mass + charge bs values == n do throw <| IO.userError "joint"
    if let some old := keys[id]? then
      unless old == direct do throw <| IO.userError "alias"
    keys := keys.insert id direct
    reference := reference.insert direct
  unless keys.size == reference.size do throw <| IO.userError "count"
  IO.println s!"{n},{rows.length},{keys.size},{active},{maxActive}"

end DBatchStudy

def main : IO Unit := do
  IO.println "widths,inputs,keys,positive_entries,max_positive"
  for n in List.range 7 ++ [318] do DBatchStudy.test n
