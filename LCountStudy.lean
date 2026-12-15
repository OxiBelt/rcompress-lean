import RCompress.Formats.Container.DirectoryMinimum

open RCompress RCompress.Container Gaps

namespace LCountStudy

def test (k n : Nat) (pos : 0 < k) : IO Unit := do
  let index := Choices.numbering k pos n
  let total := k^n
  let bits := if total == 1 then 0 else (total-1).log2+1
  unless index.count == total do throw <| IO.userError "capacity"
  let trials := min total 257
  let mut keys : Std.HashSet (List Nat) := {}
  for i in [0:trials] do
    let rank := if trials == 1 then 0 else (total-1)*i/(trials-1)
    let digits := index.unrank rank
    let rows := (headers 5 digits.val).map Entry.ptr
    unless index.rank digits == rank && rows.length == n && !keys.contains rows do
      throw <| IO.userError "packing"
    keys := keys.insert rows
  IO.println s!"{k},{n},{5+(k+3)*n},{total},{bits},{trials}"

end LCountStudy

def main : IO Unit := do
  IO.println "radix,resources,bytes,states,bits,rank_probes"
  for k in [1,2,3,4,8,11,16,128,256] do
    if pos : 0 < k then
      for n in [1,2,3,8,16,32,64] do LCountStudy.test k n pos
    else throw <| IO.userError "arity"
