import RCompress.Formats.Deflate.DPartsModel

open RCompress Wire Deflate Deflate.Dynamic Deflate.Describe
namespace DPartsStudy

def book (i : Nat) : Option Books :=
  Dynamic.make .complete 257 (Equivalence.Test.simple i (253-i) ++ [0])

def run (quick : Bool) : IO Unit := do
  let mut labels := #[]
  for i in [:254] do
    let some b := book i | throw <| IO.userError "book"
    labels := labels.push (Equivalence.mark b)
  let mut seen : Std.HashMap (List Nat) (List Nat × Nat × Bits) := {}
  for i in [:254] do
    let some b := book i | throw <| IO.userError "book"
    let key := Equivalence.mark b
    for j in [:254] do
      let t := labels[j]!
      unless (key == t) == (i == j || (i > 0 && i < 253 && i+j == 253)) do
        throw <| IO.userError "key"
    if quick && !(i ≤ 4 || i ≥ 248 || i == 126 || i == 127) then continue
    let some choice := Zeros.winner b | throw <| IO.userError "search"
    let suffix := low 4 9
    let some (parsed,tail) := readHeader .complete (choice.bits++suffix) | throw <| IO.userError "read"
    unless tail == suffix && parsed.literals == b.literals && parsed.distances == b.distances do
      throw <| IO.userError "recovered"
    let shared := seen.contains key
    if let some (m,n,h) := seen[key]? then
      unless choice.info.fields == m && choice.length == n && choice.bits != h do
        throw <| IO.userError "permutation"
    else
      seen := seen.insert key (choice.info.fields,choice.length,choice.bits)
    IO.println s!"{i},{253-i},{key.length},{choice.length},{shared},{seen.size}"

end DPartsStudy

def main (args : List String) : IO Unit := do
  IO.println "first_gap,second_gap,runs,minimum,hit,distinct"
  DPartsStudy.run (args.contains "--quick")
