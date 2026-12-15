import RCompress.Formats.Container.DirectoryGaps

open RCompress RCompress.Container RCompress.Container.Gaps

namespace LGapStudy

def all (k : Nat) : Nat → List (List (Fin k))
  | 0 => [[]]
  | n+1 => (all k n).flatMap fun xs => (List.finRange k).map (· :: xs)

def trial (k n : Nat) : IO Unit := do
  let mut words : Std.HashSet Bytes := {}
  let mut dirs : Std.HashSet (List Nat) := {}
  let width := 5+(k+3)*n
  for v in all k n do
    let bytes := data .main v
    let some f := Frame.parse bytes | throw <| IO.userError "wire"
    let d := expected f.entries
    unless d == Builder.dir (pieces v) && d.entries == headers 5 v &&
        d.entries.length == n && bytes.length == width && declared f.entries == 0 do
      throw <| IO.userError "positions"
    words := words.insert bytes
    dirs := dirs.insert (d.entries.map Entry.ptr)
  unless words.size == k^n && dirs.size == k^n do throw <| IO.userError "collision"
  IO.println s!"{k},{n},{width},{words.size},{dirs.size}"

end LGapStudy

def main : IO Unit := do
  IO.println "radix,cells,bytes,distinct_inputs,distinct_directories"
  for k in [1,2,3,4,7] do
    for n in [0,1,2,3,4,5,6] do
      if k^n ≤ 4096 then LGapStudy.trial k n
